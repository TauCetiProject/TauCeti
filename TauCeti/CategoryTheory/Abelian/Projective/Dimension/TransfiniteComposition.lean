/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Projective dimension along transfinite compositions

Let `C` be an abelian category with enough injectives. If `f : X ⟶ Y` is a transfinite composition
of monomorphisms `F j ⟶ F (j + 1)` whose cokernels have projective dimension at most `n`, then the
cokernel of `f` has projective dimension at most `n`
(`CategoryTheory.hasProjectiveDimensionLE_cokernel_of_transfiniteCompositionOfShape`). When `X` is
zero, this bounds the projective dimension of `Y` by those of the successive quotients of a
continuous well-ordered filtration of `Y`
(`CategoryTheory.hasProjectiveDimensionLE_of_transfiniteCompositionOfShape`). For modules over a
ring this is Auslander's lemma [Au, Prop. 3]; its form for an increasing family of subobjects is
`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top`.

The proof is Eklof's lemma [ET, Lemmas 1 and 17], phrased as a lifting property. Let
`0 ⟶ K ⟶ I ⟶ L ⟶ 0` be short exact with `I` injective, so that `Ext¹(Q, K)` vanishes exactly when
every morphism `Q ⟶ L` lifts to `I`. A monomorphism whose cokernel `Q` satisfies `Ext¹(Q, K) = 0`
then has the left lifting property against `I ⟶ L`
(`CategoryTheory.ShortComplex.ShortExact.hasLiftingProperty_of_subsingleton_ext_one`), and a
morphism with this lifting property has a cokernel `Q` with `Ext¹(Q, K) = 0`
(`CategoryTheory.ShortComplex.ShortExact.subsingleton_ext_one_of_hasLiftingProperty`). Left lifting
properties are stable under transfinite composition, which gives the vanishing of `Ext¹(-, K)` on
the cokernel of `f`. Higher degrees follow by dimension shifting along an injective presentation of
`K`.

## References

* [Au] M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Proposition 3, p. 68.
* [ET] P. C. Eklof and J. Trlifaj, *How to make Ext vanish*, Bull. London Math. Soc. 33 (2001),
  41–51, Lemma 1, p. 41, and Lemma 17, p. 50.
-/

public section

universe w' w v u

namespace CategoryTheory

open Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace ShortComplex.ShortExact

variable [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
include hS

/-- Let `0 ⟶ K ⟶ I ⟶ L ⟶ 0` be short exact with `I` injective. A monomorphism whose cokernel `Q`
satisfies `Ext¹(Q, K) = 0` has the left lifting property against `I ⟶ L`. -/
theorem hasLiftingProperty_of_subsingleton_ext_one {A B : C} (i : A ⟶ B) [Mono i]
    [Subsingleton (Ext.{w} (cokernel i) S.X₁ 1)] : HasLiftingProperty i S.g where
  sq_hasLift {a b} sq := by
    let a' : B ⟶ S.X₂ := Injective.factorThru a i
    have ha' : i ≫ a' = a := Injective.comp_factorThru a i
    obtain ⟨g', hg'⟩ := (hS.mk₀_comp_extClass_eq_zero_iff (cokernel.desc i (b - a' ≫ S.g)
      (by rw [Preadditive.comp_sub, ← sq.w, reassoc_of% ha', sub_self]))).1
      (Subsingleton.elim _ _)
    refine ⟨⟨⟨a' + cokernel.π i ≫ g', ?_, ?_⟩⟩⟩
    · rw [Preadditive.comp_add, ha', cokernel.condition_assoc, zero_comp, add_zero]
    · rw [Preadditive.add_comp, Category.assoc, hg', cokernel.π_desc, add_sub_cancel]

/-- Let `0 ⟶ K ⟶ I ⟶ L ⟶ 0` be short exact with `I` injective. If a morphism has the left lifting
property against `I ⟶ L`, then its cokernel `Q` satisfies `Ext¹(Q, K) = 0`. -/
theorem subsingleton_ext_one_of_hasLiftingProperty {A B : C} (i : A ⟶ B)
    [HasLiftingProperty i S.g] : Subsingleton (Ext.{w} (cokernel i) S.X₁ 1) := by
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  obtain ⟨g, rfl⟩ := hS.exists_mk₀_comp_extClass_eq e
  have sq : CommSq 0 i S.g (cokernel.π i ≫ g) := ⟨by simp⟩
  refine (hS.mk₀_comp_extClass_eq_zero_iff g).2 ⟨cokernel.desc i sq.lift (by rw [sq.fac_left]), ?_⟩
  rw [← cancel_epi (cokernel.π i), cokernel.π_desc_assoc, sq.fac_right]

end ShortComplex.ShortExact

section TransfiniteComposition

variable [EnoughInjectives C] {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J]
  [WellFoundedLT J] {X Y : C} {f : X ⟶ Y}
  (t : (MorphismProperty.monomorphisms C).TransfiniteCompositionOfShape J f)

include t in
/-- **Eklof's lemma.** If `f` is a transfinite composition of monomorphisms whose cokernels `Q`
satisfy `Extⁿ⁺¹(Q, K) = 0`, then `Extⁿ⁺¹(cokernel f, K) = 0`. -/
private lemma subsingleton_ext_cokernel [HasExt.{w} C] (n : ℕ) (K : C)
    (h : ∀ j, ¬IsMax j →
      Subsingleton (Ext.{w} (cokernel (t.F.map (homOfLE (Order.le_succ j)))) K (n + 1))) :
    Subsingleton (Ext.{w} (cokernel f) K (n + 1)) := by
  have hS := TauCeti.injectiveCokernelSequence_shortExact K
  induction n generalizing K with
  | zero =>
    let W := MorphismProperty.ofHoms fun _ : Unit ↦ cokernel.π (Injective.ι K)
    have t' : W.llp.TransfiniteCompositionOfShape J f :=
      { t.toTransfiniteCompositionOfShape with
        map_mem j hj := by
          have := t.map_mem j hj
          have := h j hj
          rw [MorphismProperty.llp_ofHoms_iff_hasLiftingProperty]
          exact hS.hasLiftingProperty_of_subsingleton_ext_one _ }
    have := (MorphismProperty.llp_ofHoms_iff_hasLiftingProperty Unit _ _).1
      (W.llp.transfiniteCompositionsOfShape_le J f t'.mem)
    exact hS.subsingleton_ext_one_of_hasLiftingProperty f
  | succ n ih =>
    have := ih (cokernel (Injective.ι K)) (fun j hj ↦
      have := h j hj
      (hS.extClass_postcomp_bijective_of_injective _ rfl).1.subsingleton)
      (TauCeti.injectiveCokernelSequence_shortExact _)
    exact (hS.extClass_postcomp_bijective_of_injective (cokernel f) rfl).2.subsingleton

include t in
/-- **Auslander's lemma.** In an abelian category with enough injectives, let `f` be a transfinite
composition of monomorphisms `F j ⟶ F (j + 1)` whose cokernels have projective dimension at most
`n`. Then the cokernel of `f` has projective dimension at most `n`. [Au, Prop. 3, p. 68] -/
theorem hasProjectiveDimensionLE_cokernel_of_transfiniteCompositionOfShape {n : ℕ}
    (h : ∀ j, ¬IsMax j →
      HasProjectiveDimensionLE (cokernel (t.F.map (homOfLE (Order.le_succ j)))) n) :
    HasProjectiveDimensionLE (cokernel f) n := by
  let := HasExt.standard C
  exact hasProjectiveDimensionLT_of_enoughInjectives _ _ fun K ↦
    subsingleton_ext_cokernel t n K fun j hj ↦
      HasProjectiveDimensionLT.subsingleton (hX := h j hj) _ _ _ le_rfl K

include t in
/-- **Auslander's lemma**, for a filtration starting at zero. In an abelian category with enough
injectives, let `Y` be the colimit of a continuous well-ordered chain of monomorphisms starting at
a zero object, whose successive cokernels have projective dimension at most `n`. Then `Y` has
projective dimension at most `n`. [Au, Prop. 3, p. 68] -/
theorem hasProjectiveDimensionLE_of_transfiniteCompositionOfShape {n : ℕ} (hX : IsZero X)
    (h : ∀ j, ¬IsMax j →
      HasProjectiveDimensionLE (cokernel (t.F.map (homOfLE (Order.le_succ j)))) n) :
    HasProjectiveDimensionLE Y n := by
  have h' := hasProjectiveDimensionLE_cokernel_of_transfiniteCompositionOfShape t h
  obtain rfl : f = 0 := hX.eq_of_src _ _
  exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ cokernelZeroIsoTarget (n + 1) h'

end TransfiniteComposition

end CategoryTheory
