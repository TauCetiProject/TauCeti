/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Approximation
public import TauCeti.Algebra.Homology.Ext.PreadditiveYoneda
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.Exact

/-!
# Projectivization on a right perpendicular category

If objects of the positive right perpendicular of `add T` admit epimorphisms from
`add T` with kernel still in the perpendicular, two such steps give a presentation
preserved by `Hom(T, -)`. The comparison on maps out of `add T` then extends to
maps out of any object of the perpendicular, with no condition on the target.

For the tilting application see Y. Miyashita, *Tilting modules of finite projective
dimension*, Math. Z. 193 (1986), §1.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty CategoryTheory.Limits

namespace TauCeti

universe w v u

variable {C : Type u} [Category.{v} C]

section

variable [Preadditive C] [HasFiniteBiproducts C] {T X : C}

/-- A right approximation by `add T` gives finite generation of the corresponding
Hom module over the opposite endomorphism ring of `T`. -/
theorem isFG_preadditiveCoyonedaObj_obj_of_isRightApproximation
    {V : C} {p : V ⟶ X} (hp : (additiveClosure T).IsRightApproximation p) :
    ModuleCat.isFG _ ((preadditiveCoyonedaObj T).obj X) := by
  have := (finiteProjectiveModules_iff.mp
    (finiteProjectiveModules_preadditiveCoyonedaObj_obj hp.prop)).1
  -- Postcomposition with p is the coyoneda map by definition.
  exact (ModuleCat.isFG_iff _).2 (Module.Finite.of_surjective
    ((preadditiveCoyonedaObj T).map p).hom fun f ↦ hp.factors (additiveClosure_self T) f)

/-- A presentation by objects of `add T` whose last arrow stays epic under
`Hom(T, -)` suffices to recover every map from `X` by projectivization. -/
theorem preadditiveCoyonedaObj_map_bijective_of_presentation
    {U V : C} (hU : additiveClosure T U) (hV : additiveClosure T V)
    {d : U ⟶ V} {p : V ⟶ X} {w : d ≫ p = 0}
    (hp : IsColimit (CokernelCofork.ofπ p w)) [Epi ((preadditiveCoyonedaObj T).map p)]
    (Y : C) : Function.Bijective ((preadditiveCoyonedaObj T).map : (X ⟶ Y) → _) := by
  let H := preadditiveCoyonedaObj T
  have : Epi p := epi_of_isColimit_cofork hp
  have h := preadditiveCoyonedaObj_map_bijective hV Y
  constructor
  · intro f g e
    apply (cancel_epi p).1
    apply h.1
    rw [Functor.map_comp, Functor.map_comp, e]
  · intro φ
    obtain ⟨f, hf⟩ := h.2 (H.map p ≫ φ)
    have hdf : d ≫ f = 0 := by
      apply (preadditiveCoyonedaObj_map_bijective hU Y).1
      rw [Functor.map_comp, hf, ← Category.assoc, ← Functor.map_comp, w,
        Functor.map_zero, zero_comp, Functor.map_zero]
    obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' hp f hdf
    -- The cofork projection is p by definition.
    have hg : p ≫ g = f := hg
    refine ⟨g, (cancel_epi (H.map p)).1 ?_⟩
    rw [← Functor.map_comp, hg, hf]

end

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Abelian C] [HasExt.{w} C] {T X : C}

/-- The Hom sequence is short exact when the first term lies in the positive right
perpendicular of the additive closure of the representing object. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.map_preadditiveCoyonedaObj_of_perp
    {S : ShortComplex C} (hS : S.ShortExact)
    (h : (additiveClosure T).positiveExtRightOrthogonal.{w} S.X₁) :
    (S.map (preadditiveCoyonedaObj T)).ShortExact :=
  hS.map_preadditiveCoyonedaObj_of_subsingleton_ext (subsingleton_of_forall_eq 0
    (extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 h 0) (additiveClosure_self T)))

/-- If every object of the perpendicular admits an epimorphism from `add T` with kernel
in the perpendicular, each has an `add T` presentation preserved by `Hom(T, -)`. -/
theorem exists_presentation_of_positiveExtRightOrthogonal
    (hcover : ∀ ⦃Y⦄, (additiveClosure T).positiveExtRightOrthogonal.{w} Y →
      ∃ (B : C) (p : B ⟶ Y), additiveClosure T B ∧ Epi p ∧
        (additiveClosure T).positiveExtRightOrthogonal.{w} (kernel p))
    (hX : (additiveClosure T).positiveExtRightOrthogonal.{w} X) :
    ∃ (U V : C) (d : U ⟶ V) (p : V ⟶ X) (h : d ≫ p = 0),
      additiveClosure T U ∧ additiveClosure T V ∧ (ShortComplex.mk d p h).Exact ∧
      Epi p ∧ ((ShortComplex.mk d p h).map (preadditiveCoyonedaObj T)).Exact ∧
      Epi ((preadditiveCoyonedaObj T).map p) := by
  let H := preadditiveCoyonedaObj T
  have aux {Y Z : C} (f : Y ⟶ Z) [Epi f]
      (hk : (additiveClosure T).positiveExtRightOrthogonal.{w} (kernel f)) :
      ((ShortComplex.kernelSequence f).map H).ShortExact :=
    (kernelSequence_shortExact f).map_preadditiveCoyonedaObj_of_perp hk
  obtain ⟨V, p, hV, hp, hk⟩ := hcover hX
  obtain ⟨U, q, hU, hq, hl⟩ := hcover hk
  have h := aux p hk
  have : Epi (H.map q) := (aux q hl).epi_g
  have hz : (q ≫ kernel.ι p) ≫ p = 0 := by simp
  refine ⟨U, V, q ≫ kernel.ι p, p, hz, hU, hV, ?_, hp, ?_, h.epi_g⟩
  · exact (ShortComplex.exact_mk_epi_comp_iff q _ _ hz (kernel.condition p)).2
      (ShortComplex.kernelSequence_exact p)
  · exact ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono
      ((ShortComplex.mk _ _ hz).map H).zero (H.map q) (H.map (kernel.ι p)) (H.map p)
      (𝟙 _) (H.map_comp _ _) (Category.comp_id _).symm
      ((ShortComplex.kernelSequence p).map H).zero h.exact

/-- Projectivization recovers maps out of the perpendicular whenever its objects admit
epimorphisms from `add T` with kernel in that same perpendicular. -/
theorem preadditiveCoyonedaObj_map_bijective_of_positiveExtRightOrthogonal
    (hcover : ∀ ⦃Y⦄, (additiveClosure T).positiveExtRightOrthogonal.{w} Y →
      ∃ (B : C) (p : B ⟶ Y), additiveClosure T B ∧ Epi p ∧
        (additiveClosure T).positiveExtRightOrthogonal.{w} (kernel p))
    (hX : (additiveClosure T).positiveExtRightOrthogonal.{w} X) (Y : C) :
    Function.Bijective ((preadditiveCoyonedaObj T).map : (X ⟶ Y) → _) := by
  obtain ⟨_, _, _, _, _, hU, hV, hex, hp, _, hmap⟩ :=
    exists_presentation_of_positiveExtRightOrthogonal hcover hX
  exact preadditiveCoyonedaObj_map_bijective_of_presentation hU hV hex.gIsCokernel Y

end TauCeti
