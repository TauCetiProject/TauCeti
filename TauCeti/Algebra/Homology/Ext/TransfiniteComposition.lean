/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import TauCeti.Algebra.Homology.Ext.Basic

import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Eklof's lemma: `Ext` vanishing along transfinite compositions

Let `C` be an abelian category with enough injectives and let `K` be an object of `C`. If
`f : X ⟶ Y` is a transfinite composition of monomorphisms `F j ⟶ F (j + 1)` whose cokernels `Q`
satisfy `Extⁿ⁺¹(Q, K) = 0`, then `Extⁿ⁺¹(cokernel f, K) = 0`
(`CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.subsingleton_ext_cokernel`).
This is Eklof's lemma [ET, Lemmas 1 and 17].

The proof phrases the vanishing of `Ext¹` as a lifting property. Let `0 ⟶ K ⟶ I ⟶ L ⟶ 0` be the
chosen injective presentation of `K`. A monomorphism whose cokernel `Q` satisfies
`Ext¹(Q, K) = 0` has the left lifting property against `I ⟶ L`
(`CategoryTheory.ShortComplex.ShortExact.hasLiftingProperty_of_subsingleton_ext_one`), and a
morphism with this lifting property has a cokernel `Q` with `Ext¹(Q, K) = 0`
(`CategoryTheory.ShortComplex.ShortExact.subsingleton_ext_one_of_hasLiftingProperty`). Left lifting
properties are stable under transfinite composition, which gives the case of degree one. Higher
degrees follow by dimension shifting along the injective presentation of `K`.

## References

* [ET] P. C. Eklof and J. Trlifaj, *How to make Ext vanish*, Bull. London Math. Soc. 33 (2001),
  41–51, Lemma 1, p. 41, and Lemma 17, p. 50.
-/

public section

universe w' w v u

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape

open Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] {X Y : C}
  {f : X ⟶ Y} (t : (monomorphisms C).TransfiniteCompositionOfShape J f)

include t in
/-- **Eklof's lemma.** In an abelian category with enough injectives, let `f` be a transfinite
composition of monomorphisms `F j ⟶ F (j + 1)` whose cokernels `Q` satisfy `Extⁿ⁺¹(Q, K) = 0`.
Then `Extⁿ⁺¹(cokernel f, K) = 0`. [ET, Lemmas 1 and 17] -/
theorem subsingleton_ext_cokernel [HasExt.{w} C] (n : ℕ) (K : C)
    (h : ∀ j, ¬IsMax j →
      Subsingleton (Ext.{w} (cokernel (t.F.map (homOfLE (Order.le_succ j)))) K (n + 1))) :
    Subsingleton (Ext.{w} (cokernel f) K (n + 1)) := by
  have hS := TauCeti.injectiveCokernelSequence_shortExact K
  induction n generalizing K with
  | zero =>
    let W := ofHoms fun _ : Unit ↦ cokernel.π (Injective.ι K)
    have t' : W.llp.TransfiniteCompositionOfShape J f :=
      { t.toTransfiniteCompositionOfShape with
        map_mem j hj := by
          have := t.map_mem j hj
          have := h j hj
          rw [llp_ofHoms_iff_hasLiftingProperty]
          exact hS.hasLiftingProperty_of_subsingleton_ext_one _ }
    have := (llp_ofHoms_iff_hasLiftingProperty Unit _ _).1
      (W.llp.transfiniteCompositionsOfShape_le J f t'.mem)
    have := Ext.subsingleton_of_injective.{w} (cokernel f) (Injective.under K) 0
    exact hS.subsingleton_ext_one_of_hasLiftingProperty f
  | succ n ih =>
    have := ih (cokernel (Injective.ι K)) (fun j hj ↦
      have := h j hj
      (hS.extClass_postcomp_bijective_of_injective _ rfl).1.subsingleton)
      (TauCeti.injectiveCokernelSequence_shortExact _)
    exact (hS.extClass_postcomp_bijective_of_injective (cokernel f) rfl).2.subsingleton

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape
