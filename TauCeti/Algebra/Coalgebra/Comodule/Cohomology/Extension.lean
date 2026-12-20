/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Functor
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# The cohomology class of an extension of comodules

Let `H` be a commutative Hopf algebra over `R`, flat over `R`, for example the coordinate ring of
a flat affine group scheme `G` over `R`. Let `0 → V → M → W → 0` be a short exact sequence of
`H`-comodules with `W` finite and projective over `R`. The functor `Hom_R(W, -)` is exact,
so the sequence
`0 → Hom_R(W, V) → Hom_R(W, M) → Hom_R(W, W) → 0` of comodules is exact. The image of the identity
of `W` under the connecting map is a class in `H¹(H, Hom_R(W, V))`. This file proves that the
extension splits if and only if this class is zero.

Thus the vanishing of `H¹(G, Hom(W, V))` implies that every extension of `W` by `V` splits. This is
the step that translates conditions on extensions into conditions on rational cohomology, for
example in Donkin's criterion for good filtrations.

## Main definitions

* `ShortComplex.ShortExact.extensionClass`: the cohomology class of an extension.

## Main results

* `ShortComplex.ShortExact.extensionClass_eq_zero_iff`: an extension splits if and only if its
  class is zero.
* `ShortComplex.ShortExact.nonempty_splitting_of_isZero_cohomology`: every extension of `W` by
  `V` splits if `H¹(H, Hom_R(W, V)) = 0`.
* `ShortComplex.ShortExact.exists_comp_eq_of_isZero_cohomology`: in this case morphisms out of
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

open TauCeti TauCeti.Comodule TauCeti.Comodule.Cohomology

attribute [local instance] Comodule.linearHom

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [HopfAlgebra R H] [Module.Flat R H]
variable {S : ShortComplex (ComoduleCat.{u, v, max v w} R H)} (hS : S.ShortExact)
variable [Module.Finite R S.X₃] [Module.Projective R S.X₃]

/-- The **cohomology class of an extension** `0 → V → M → W → 0` of comodules, with `W` finite and
projective over the base. It is the image of the identity of `W` under the connecting map
`Hom_R(W, W)ᴴ → H¹(H, Hom_R(W, V))`. -/
noncomputable def extensionClass :
    cohomology.{u, v, max v w} R H ((ComoduleCat.linearHomFunctor S.X₃).obj S.X₁) 1 :=
  (Cohomology.δ (ComoduleCat.shortExact_map_linearHomFunctor S.X₃ hS) 0 1 rfl).hom
    ((cohomologyZeroIso R H ((ComoduleCat.linearHomFunctor S.X₃).obj S.X₃)).inv.hom
      ((fixedLinearHomEquiv (R := R) (H := H) (M := S.X₃) (N := S.X₃)).symm (𝟙 S.X₃)))

/-- The class of an extension is the connecting image of the identity. -/
theorem extensionClass_def :
    extensionClass hS =
      (Cohomology.δ (ComoduleCat.shortExact_map_linearHomFunctor S.X₃ hS) 0 1 rfl).hom
      ((cohomologyZeroIso R H ((ComoduleCat.linearHomFunctor S.X₃).obj S.X₃)).inv.hom
        ((fixedLinearHomEquiv (R := R) (H := H) (M := S.X₃) (N := S.X₃)).symm (𝟙 S.X₃))) :=
  (rfl)

omit [Module.Finite R S.X₃] [Module.Projective R S.X₃] in
/-- The connecting image of a morphism from a finite projective comodule is zero precisely
when the morphism lifts through the surjection. -/
theorem δ_fixedLinearHomEquiv_symm_eq_zero_iff (W : ComoduleCat.{u, v, max v w} R H)
    [Module.Finite R W] [Module.Projective R W] (c : W ⟶ S.X₃) :
    (Cohomology.δ (ComoduleCat.shortExact_map_linearHomFunctor W hS) 0 1 rfl).hom
      ((cohomologyZeroIso R H ((ComoduleCat.linearHomFunctor W).obj S.X₃)).inv.hom
        ((fixedLinearHomEquiv (R := R) (H := H) (M := W) (N := S.X₃)).symm c)) = 0 ↔
      ∃ b : W ⟶ S.X₂, b ≫ S.g = c := by
  refine (δ_zero_eq_zero_iff (ComoduleCat.shortExact_map_linearHomFunctor W hS)
    ((fixedLinearHomEquiv (R := R) (H := H) (M := W) (N := S.X₃)).symm c)).trans ?_
  -- ShortComplex.map uses postcomposition by S.g for the linear Hom functor.
  -- On underlying comodule maps, b ≫ S.g is (hom S.g).comp (hom b).
  rw [← Set.mem_range]
  exact Comodule.Hom.mem_range_fixedMap_iff_exists_comp_eq
    (ComoduleCat.hom R H S.g) (ComoduleCat.hom R H c)

/-- **An extension of comodules splits if and only if its cohomology class is zero.** -/
theorem extensionClass_eq_zero_iff : extensionClass hS = 0 ↔ Nonempty S.Splitting := by
  rw [extensionClass_def]
  refine (δ_fixedLinearHomEquiv_symm_eq_zero_iff hS S.X₃ (𝟙 S.X₃)).trans ?_
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩,
    fun ⟨s⟩ ↦ ⟨s.s, s.s_g⟩⟩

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
    (c : W ⟶ S.X₃) : ∃ b : W ⟶ S.X₂, b ≫ S.g = c :=
  (δ_fixedLinearHomEquiv_symm_eq_zero_iff hS W c).mp
    ((ModuleCat.isZero_iff_subsingleton.mp h).elim _ _)

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti.Comodule.Cohomology

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [HopfAlgebra R H] [Module.Flat R H]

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
  obtain ⟨c, rfl⟩ := hT.exists_mk₀_comp_extClass_eq α
  obtain ⟨b, hb⟩ :=
    ShortComplex.ShortExact.exists_comp_eq_of_isZero_cohomology.{u, v, max u w}
      hT W h c
  exact (hT.mk₀_comp_extClass_eq_zero_iff c).mpr ⟨b, hb⟩

end TauCeti.Comodule.Cohomology
