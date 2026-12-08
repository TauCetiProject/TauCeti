/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.Decreasing
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.Basic.Countable.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Connected

/-!
# Graded pieces detect isomorphisms of complete filtrations

A morphism of finitely filtered objects that is an isomorphism on every graded piece is an
isomorphism (`CategoryTheory.FilteredObject.isIso_of_isIso_gr`). This file proves the same for
decreasing filtrations that are exhaustive and complete but need not be finite, in an abelian
category with exact sequential colimits
(`CategoryTheory.FilteredObject.isIso_of_isIso_gr_of_isComplete`). This is the step from graded
pieces to abutments in the comparison theorem for strongly converging spectral sequences.

The argument passes twice to the limit. First, for each `q`, the morphism
`X / F^q ⟶ Y / G^q` induced on quotients is an isomorphism: descending induction handles each
step `F^p` with `p ≤ q`, and exhaustiveness passes to their union. Surjectivity needs only that
the target filtration is exhaustive. Injectivity needs the exactness of sequential colimits: under
it, the underlying object of an exhaustive filtration is the colimit of its steps
(`CategoryTheory.FilteredObject.IsExhaustive.isColimit`), and kernels can be compared on each step
(`CategoryTheory.Limits.IsColimit.comp_eq_zero_of_comp_eq_zero`). Second, completeness presents
`X` and `Y` as the limits of the quotients `X / F^q` and `Y / G^q`.

Completeness cannot be dropped: the inclusion `ℤ ⟶ ℤ_ℓ`, both filtered `ℓ`-adically, is an
isomorphism on every graded piece, and `ℤ` is not complete.

## Main results

* `CategoryTheory.FilteredObject.isExhaustive_iff_nonempty_isColimit`: when colimits of shape `I`
  are exact, a filtration indexed by a connected category `I` is exhaustive exactly when its
  underlying object is the colimit of its steps.
* `CategoryTheory.FilteredObject.isIso_of_isIso_gr_of_isComplete`: a morphism of exhaustive and
  complete decreasing filtrations which is an isomorphism on every graded piece is an isomorphism
  of filtered objects.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 5.2.12 (Comparison Theorem) and its proof.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.FilteredObject

variable {C : Type*} [Category* C]

section Colimit

variable {I : Type*} [Category* I] (F : FilteredObject C I)

/-- A filtration is exhaustive if its underlying object is the colimit of its steps, through the
inclusions `F_i ⟶ X`. -/
theorem isExhaustive_of_isColimit (h : IsColimit (Cocone.mk F.X F.filtration.ι)) :
    F.IsExhaustive := by
  refine F.isExhaustive_iff.2 fun S hS ↦ ?_
  let s : Cocone F.filtrationDiagram :=
    { pt := S
      ι :=
        { app i := Subobject.ofMkLE (F.stepι i) S ((F.mk_stepι i).le.trans (hS i))
          naturality i j f := by
            rw [filtrationDiagram_map, ← cancel_mono S.arrow]
            simp } }
  have hs : h.desc s ≫ S.arrow = 𝟙 F.X := h.hom_ext fun i ↦ by
    simpa [s] using h.fac_assoc s i S.arrow
  have : IsSplitEpi S.arrow := ⟨⟨h.desc s, hs⟩⟩
  have := isIso_of_mono_of_isSplitEpi S.arrow
  exact (Subobject.isIso_arrow_iff_eq_top S).1 this

/-- If colimits of shape `I` are exact, the underlying object of an exhaustive filtration indexed
by a connected category `I` is the colimit of its steps. -/
noncomputable def IsExhaustive.isColimit [Abelian C] [IsConnected I] [HasColimitsOfShape I C]
    [HasExactColimitsOfShape I C] {F : FilteredObject C I} (hF : F.IsExhaustive) :
    IsColimit (Cocone.mk F.X F.filtration.ι) :=
  let P := colimit.isColimit F.filtrationDiagram
  have hfac (i : I) :
      colimit.ι F.filtrationDiagram i ≫ P.desc (Cocone.mk F.X F.filtration.ι) = F.stepι i := by
    simpa using P.fac (Cocone.mk F.X F.filtration.ι) i
  have : Mono F.filtration.ι := NatTrans.mono_of_mono_app _
  have : Mono (P.desc (Cocone.mk F.X F.filtration.ι)) :=
    colim.map_mono' F.filtration.ι P (isColimitConstCocone I F.X) _
      fun i ↦ (P.fac (Cocone.mk F.X F.filtration.ι) i).trans (Category.comp_id _).symm
  have : IsIso (P.desc (Cocone.mk F.X F.filtration.ι)) :=
    (Subobject.isIso_iff_mk_eq_top (P.desc (Cocone.mk F.X F.filtration.ι))).2 <|
      F.isExhaustive_iff.1 hF _ fun i ↦
        (F.mk_stepι i).symm.le.trans (Subobject.mk_le_mk_of_comm (colimit.ι _ i) (hfac i))
  IsColimit.ofPointIso P

/-- If colimits of shape `I` are exact, a filtration indexed by a connected category `I` is
exhaustive exactly when its underlying object is the colimit of its steps. -/
theorem isExhaustive_iff_nonempty_isColimit [Abelian C] [IsConnected I] [HasColimitsOfShape I C]
    [HasExactColimitsOfShape I C] :
    F.IsExhaustive ↔ Nonempty (IsColimit (Cocone.mk F.X F.filtration.ι)) :=
  ⟨fun hF ↦ ⟨hF.isColimit⟩, fun ⟨h⟩ ↦ F.isExhaustive_of_isColimit h⟩

end Colimit

section Decreasing

variable [Abelian C] {F G : FilteredObject C ℤᵒᵖ} (φ : F ⟶ G)

/-- If a filtered morphism `φ` is a monomorphism on every graded piece, then a morphism `t` into
a step `F^p` is sent into `F^q` as soon as `φ ∘ t` lands in `G^q`. -/
private lemma comp_stepι_comp_cokernel_π_eq_zero (hφ : ∀ p, Mono ((gr p).map φ)) (p q : ℤ)
    {W : C} (t : W ⟶ F.filtration.obj (op p))
    (ht : t ≫ F.stepι (op p) ≫ φ.hom ≫ cokernel.π (G.stepι (op q)) = 0) :
    t ≫ F.stepι (op p) ≫ cokernel.π (F.stepι (op q)) = 0 := by
  obtain hqp | hpq := le_or_gt q p
  · rw [← F.stepMap_stepι (homOfLE hqp).op, Category.assoc, cokernel.condition, comp_zero,
      comp_zero]
  replace hpq := hpq.le
  induction p, hpq using Int.leInductionDown generalizing W with
  | base => simp
  | pred p hpq ih =>
    have ih' : ∀ {W : C} (t : W ⟶ F.filtration.obj (op (p - 1 + 1))),
        t ≫ F.stepι (op (p - 1 + 1)) ≫ φ.hom ≫ cokernel.π (G.stepι (op q)) = 0 →
          t ≫ F.stepι (op (p - 1 + 1)) ≫ cokernel.π (F.stepι (op q)) = 0 := by
      rw [sub_add_cancel]
      exact ih
    have hpq' : p - 1 + 1 ≤ q := by lia
    -- the inclusions `F^p ⟶ F^{p-1}` and `G^p ⟶ G^{p-1}`, with cokernels `gr^{p-1}`
    let fF := F.stepMap (homOfLE (Int.le_add_one (le_refl (p - 1)))).op
    let fG := G.stepMap (homOfLE (Int.le_add_one (le_refl (p - 1)))).op
    have : Mono (cokernel.map fF fG _ _ (φ.stepMap_natTrans_app _).symm) := hφ (p - 1)
    -- `φ ∘ t` lands in `G^q ⊆ G^p`, so it vanishes in `gr^{p-1} G`
    have h₁ : t ≫ φ.natTrans.app (op (p - 1)) ≫ cokernel.π fG = 0 := by
      have hG : (ShortComplex.mk (G.stepι (op q)) (cokernel.π (G.stepι (op q)))
          (cokernel.condition _)).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      obtain ⟨A, π, _, x, hx⟩ := hG.exact_up_to_refinements
        (t ≫ φ.natTrans.app (op (p - 1)) ≫ G.stepι (op (p - 1))) (by simpa using ht)
      have hx' :
          π ≫ t ≫ φ.natTrans.app (op (p - 1)) = x ≫ G.stepMap (homOfLE hpq').op ≫ fG := by
        rw [← cancel_mono (G.stepι (op (p - 1)))]
        simpa [fG] using hx
      rw [← cancel_epi π, comp_zero, reassoc_of% hx']
      simp
    -- so `t` vanishes in `gr^{p-1} F`
    have h₂ : t ≫ cokernel.π fF = 0 := by
      rw [← cancel_mono (cokernel.map fF fG _ _ (φ.stepMap_natTrans_app _).symm), zero_comp]
      simpa using h₁
    -- and lifts, up to refinement, to `F^p`, where the claim holds by induction
    have hF : (ShortComplex.mk fF (cokernel.π fF) (cokernel.condition _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    obtain ⟨A, π, _, x, hx'⟩ := hF.exact_up_to_refinements t h₂
    have := ih' x (by
      have h := hx' =≫ (F.stepι (op (p - 1)) ≫ φ.hom ≫ cokernel.π (G.stepι (op q)))
      simp only [Category.assoc, fF, F.stepMap_stepι_assoc, ht, comp_zero] at h
      exact h.symm)
    rw [← cancel_epi π, comp_zero, reassoc_of% hx', F.stepMap_stepι_assoc]
    exact this

/-- If a filtered morphism `φ` is an epimorphism on every graded piece, a morphism out of `G.X`
which kills `φ` and the step `G^q` kills every step of `G`. -/
private lemma stepι_comp_eq_zero (hφ : ∀ p, Epi ((gr p).map φ)) {Q : C} (κ : G.X ⟶ Q)
    (hκ : φ.hom ≫ κ = 0) (q : ℤ) (hq : G.stepι (op q) ≫ κ = 0) (p : ℤ) :
    G.stepι (op p) ≫ κ = 0 := by
  obtain hqp | hpq := le_or_gt q p
  · rw [← G.stepMap_stepι (homOfLE hqp).op, Category.assoc, hq, comp_zero]
  replace hpq := hpq.le
  induction p, hpq using Int.leInductionDown with
  | base => exact hq
  | pred p _ ih =>
    have ih' : G.stepι (op (p - 1 + 1)) ≫ κ = 0 := by
      rw [sub_add_cancel]
      exact ih
    let fF := F.stepMap (homOfLE (Int.le_add_one (le_refl (p - 1)))).op
    let fG := G.stepMap (homOfLE (Int.le_add_one (le_refl (p - 1)))).op
    have : Epi (cokernel.map fF fG _ _ (φ.stepMap_natTrans_app _).symm) := hφ (p - 1)
    -- `G^{p-1} ⟶ Q` kills `G^p`, so it factors through `gr^{p-1} G`
    have h₁ : fG ≫ G.stepι (op (p - 1)) ≫ κ = 0 := by
      simpa [fG] using ih'
    -- and the factorisation vanishes on the image of `gr^{p-1} F`, which is everything
    have h₂ : cokernel.desc fG _ h₁ = 0 := by
      rw [← cancel_epi (cokernel.map fF fG _ _ (φ.stepMap_natTrans_app _).symm),
        ← cancel_epi (cokernel.π fF)]
      simp [hκ]
    rw [← cokernel.π_desc _ _ h₁, h₂, comp_zero]

/-- If a filtered morphism `φ` from an exhaustive filtration is a monomorphism on every graded
piece, and sequential colimits are exact, `φ` induces monomorphisms `X / F^q ⟶ Y / G^q`. -/
private lemma mono_cokernel_map [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (hF : F.IsExhaustive) (hφ : ∀ p, Mono ((gr p).map φ)) (q : ℤ) :
    Mono (cokernel.map (F.stepι (op q)) (G.stepι (op q)) (φ.natTrans.app (op q)) φ.hom
      (φ.natTrans_app_stepι _)) := by
  -- exactness passes from `ℕ` to `ℤᵒᵖ` along a final functor `ℕ ⥤ ℤᵒᵈ ≌ ℤᵒᵖ`
  have : Countable ℤᵒᵈ := inferInstanceAs (Countable ℤ)
  have := Functor.Final.hasColimitsOfShape_of_final (E := C)
    (IsFiltered.sequentialFunctor ℤᵒᵈ ⋙ (orderDualEquivalence ℤ).functor)
  have := hasExactColimitsOfShape_of_final C
    (IsFiltered.sequentialFunctor ℤᵒᵈ ⋙ (orderDualEquivalence ℤ).functor)
  have := IsFiltered.isConnected ℤᵒᵖ
  -- a morphism into `X` which `φ` sends into `G^q` lands in `F^q`
  have hker :
      kernel.ι (φ.hom ≫ cokernel.π (G.stepι (op q))) ≫ cokernel.π (F.stepι (op q)) = 0 :=
    hF.isColimit.comp_eq_zero_of_comp_eq_zero _ _ (fun j _ t ht ↦ by
      simpa using comp_stepι_comp_cokernel_π_eq_zero φ hφ j.unop q t (by simpa using ht)) _
      (kernel.condition _)
  refine Preadditive.mono_of_cancel_zero _ fun u hu ↦ ?_
  obtain ⟨A, π, _, t, ht⟩ := surjective_up_to_refinements_of_epi (cokernel.π (F.stepι (op q))) u
  have htφ : t ≫ φ.hom ≫ cokernel.π (G.stepι (op q)) = 0 := by
    have := π ≫= hu
    rw [comp_zero, ← Category.assoc, ht, Category.assoc] at this
    simpa using this
  rw [← cancel_epi π, comp_zero, ht, ← kernel.lift_ι _ t htφ, Category.assoc, hker, comp_zero]

/-- If a filtered morphism `φ` into an exhaustive filtration is an epimorphism on every graded
piece, `φ` induces epimorphisms `X / F^q ⟶ Y / G^q`. -/
private lemma epi_cokernel_map (hG : G.IsExhaustive) (hφ : ∀ p, Epi ((gr p).map φ)) (q : ℤ) :
    Epi (cokernel.map (F.stepι (op q)) (G.stepι (op q)) (φ.natTrans.app (op q)) φ.hom
      (φ.natTrans_app_stepι _)) := by
  let f := φ.hom ≫ cokernel.π (G.stepι (op q))
  -- `Y ⟶ Y / G^q ⟶ coker f` kills `φ` and `G^q`, hence every step of `G`, hence everything
  let κ := cokernel.π (G.stepι (op q)) ≫ cokernel.π f
  have hκ : κ = 0 := by
    have hstep (i : ℤᵒᵖ) : G.stepι i ≫ κ = 0 :=
      stepι_comp_eq_zero φ hφ κ (by rw [← Category.assoc]; exact cokernel.condition f) q
        (by simp [κ]) i.unop
    have : IsIso (kernel.ι κ) := (Subobject.isIso_iff_mk_eq_top _).2 <|
      G.isExhaustive_iff.1 hG _ fun i ↦ (G.mk_stepι i).symm.le.trans <|
        Subobject.mk_le_mk_of_comm (kernel.lift κ _ (hstep i)) (kernel.lift_ι _ _ _)
    rw [← cancel_epi (kernel.ι κ), kernel.condition, comp_zero]
  have : Epi f := Abelian.epi_of_cokernel_π_eq_zero _ <|
    (cancel_epi (cokernel.π (G.stepι (op q)))).1 (hκ.trans comp_zero.symm)
  exact epi_of_epi_fac (cokernel.π_desc _ _ _)

/-- **Graded pieces detect isomorphisms of complete filtrations.** In an abelian category with
exact sequential colimits, a morphism of exhaustive and complete decreasing filtrations that is
an isomorphism on every graded piece is an isomorphism of filtered objects: on the underlying
objects and on every step. -/
theorem isIso_of_isIso_gr_of_isComplete [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (hF : F.IsExhaustive) (hG : G.IsExhaustive) (hF' : F.IsComplete) (hG' : G.IsComplete)
    (h : ∀ p, IsIso ((gr p).map φ)) : IsIso φ := by
  -- `φ` induces isomorphisms on the quotients `X / F^q ⟶ Y / G^q`
  have hq (j : ℤᵒᵖ) : IsIso (cokernel.map (F.stepι j) (G.stepι j) (φ.natTrans.app j) φ.hom
      (φ.natTrans_app_stepι _)) := by
    have := mono_cokernel_map φ hF (fun p ↦ inferInstance) j.unop
    have := epi_cokernel_map φ hG (fun p ↦ inferInstance) j.unop
    exact isIso_of_mono_of_epi _
  let e : F.quotientDiagram ≅ G.quotientDiagram := NatIso.ofComponents
    (fun j ↦ @asIso _ _ _ _ _ (hq j))
    (fun f ↦ by
      apply (cancel_epi (cokernel.π _)).1
      simp [quotientDiagram])
  -- so, passing to the limits, on the underlying objects
  have hX : IsIso φ.hom := by
    have heq : (hF'.isLimit.conePointsIsoOfNatIso hG'.isLimit e).hom = φ.hom :=
      hG'.isLimit.hom_ext fun j ↦ by
        rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
        exact cokernel.π_desc _ _ _
    rw [← heq]
    exact Iso.isIso_hom _
  -- and on the steps, which are the kernels of `X ⟶ X / F^q` and `Y ⟶ Y / G^q`
  refine (isIso_iff φ).2 ⟨hX, fun j ↦ ?_⟩
  have : Mono (φ.natTrans.app j) := mono_of_mono_fac (φ.natTrans_app_stepι j)
  have hlift : (G.stepι j ≫ inv φ.hom) ≫ cokernel.π (F.stepι j) = 0 := by
    rw [← cancel_mono (cokernel.map (F.stepι j) (G.stepι j) (φ.natTrans.app j) φ.hom
      (φ.natTrans_app_stepι _))]
    simp
  have : Epi (φ.natTrans.app j) := epi_of_epi_fac (f := Abelian.monoLift _ _ hlift)
    (h := 𝟙 _) (by rw [← cancel_mono (G.stepι j)]; simp)
  exact isIso_of_mono_of_epi _

end Decreasing

end CategoryTheory.FilteredObject
