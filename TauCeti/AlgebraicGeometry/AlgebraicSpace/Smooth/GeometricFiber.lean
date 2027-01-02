/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricFiber

/-!
# Smoothness of morphisms of algebraic spaces on geometric fibres

A flat morphism `f : F ⟶ G` of algebraic spaces locally of finite presentation is smooth as soon as
its geometric fibres are smooth: for every algebraically closed field `Ω` and every point
`Spec Ω ⟶ G`, the base change `F ×_G Spec Ω ⟶ Spec Ω` is smooth. On étale charts this is the
statement for schemes, `AlgebraicGeometry.Smooth.of_forall_smooth_geometricFiber`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.of_forall_pullback_snd_isAlgClosed`: the criterion.
* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.iff_forall_pullback_snd_isAlgClosed`: a morphism of
  algebraic spaces is smooth exactly when it is flat and locally of finite presentation with smooth
  geometric fibres.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces.SmoothSpace

open _root_.AlgebraicGeometry

universe u

variable {F G : SchemePresheaf.{u}} {f : F ⟶ G}

/-- **Smoothness is tested on geometric fibres**: a flat morphism of algebraic spaces locally of
finite presentation is smooth if its base changes along all points `Spec Ω ⟶ G` with values in
algebraically closed fields are smooth. -/
theorem of_forall_pullback_snd_isAlgClosed (hf : FlatSpace f)
    (hf' : LocallyOfFinitePresentationSpace f)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : yoneda.obj (Spec (.of Ω)) ⟶ G),
      SmoothSpace (pullback.snd f s)) : SmoothSpace f := by
  obtain ⟨U, V, a, c, r, ha, hc, w, -⟩ := EtaleLocal.iff_exists_square.1 (flatSpace_def ▸ hf)
  -- Replace the chart `U ⟶ V` of `f` by `q : U ×_G V ⟶ V`. The projection `p : U ×_G V ⟶ U` is
  -- étale, and surjective because it has a section.
  let p := hc.rep.snd (a ≫ f)
  let q := hc.rep.fst' (a ≫ f)
  have hW : IsPullback (yoneda.map q) (yoneda.map p) c (a ≫ f) := hc.rep.isPullback' (a ≫ f)
  have : Etale p := hc.property_snd (a ≫ f)
  have : Surjective p := by
    let σ : U ⟶ hc.rep.pullback (a ≫ f) := hc.rep.lift' r (𝟙 U) (by simp [w])
    have hσ : σ ≫ p = 𝟙 U := hc.rep.lift'_snd _ _ _
    have : Surjective (σ ≫ p) := hσ ▸ (inferInstance : Surjective (𝟙 U))
    exact .of_comp σ p
  have ha' := ha.yoneda_map_comp p
  have w' : (yoneda.map p ≫ a) ≫ f = yoneda.map q ≫ c := (Category.assoc _ _ _).trans hW.w.symm
  have : Flat q := (FlatSpace.iff_of_etaleAtlas ha' hc w').1 hf
  have : LocallyOfFinitePresentation q :=
    (LocallyOfFinitePresentationSpace.iff_of_etaleAtlas ha' hc w').1 hf'
  refine (iff_of_etaleAtlas ha' hc w').2 (.of_forall_smooth_geometricFiber q fun x ↦ ?_)
  -- The geometric fibre of `q` is an étale chart of the geometric fibre of `f`.
  let s := V.fromSpecAlgebraicClosure x
  have sq := IsPullback.of_hasPullback f (yoneda.map s ≫ c)
  have hΩ := ((IsPullback.of_hasPullback q s).map yoneda).paste_horiz hW.flip
  let b := sq.lift ((yoneda.map (pullback.fst q s) ≫ yoneda.map p) ≫ a)
    (yoneda.map (pullback.snd q s)) ((Category.assoc _ _ _).trans hΩ.w)
  have hb : IsPullback (yoneda.map (pullback.fst q s) ≫ yoneda.map p) b a
      (pullback.fst f (yoneda.map s ≫ c)) := hΩ.of_bot' sq
  exact (smoothSpace_def ▸ h _ (yoneda.map s ≫ c) : EtaleLocal @Smooth _).prop (b := 𝟙 _)
    ((relative_isStableUnderBaseChange _).of_isPullback hb ha.etale) (EtaleAtlas.of_isIso _).etale
    ((sq.lift_snd _ _ _).trans (Category.comp_id _).symm)

/-- A morphism of algebraic spaces is smooth exactly when it is flat and locally of finite
presentation and its geometric fibres are smooth. -/
theorem iff_forall_pullback_snd_isAlgClosed :
    SmoothSpace f ↔ FlatSpace f ∧ LocallyOfFinitePresentationSpace f ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : yoneda.obj (Spec (.of Ω)) ⟶ G),
        SmoothSpace (pullback.snd f s) :=
  ⟨fun h ↦ ⟨h.flatSpace, h.locallyOfFinitePresentationSpace,
      fun _ _ _ s ↦ h.pullback_snd ⟨_, 𝟙 _, .of_isIso _⟩ s⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ of_forall_pullback_snd_isAlgClosed h₁ h₂ h₃⟩

end TauCeti.AlgebraicGeometry.Spaces.SmoothSpace
