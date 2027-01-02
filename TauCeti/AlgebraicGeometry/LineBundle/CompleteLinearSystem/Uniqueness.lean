/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.UniversalProperty
import TauCeti.AlgebraicGeometry.Modules.Reflexive.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.LineQuotient
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Uniqueness of complete linear system points from their Cartier zero ideals -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules FiniteLocallyFreeSheaf ProjectiveBundles

universe u

section Evaluation

variable {S X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
  (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj) (b : T ⟶ S)

local notation "Q" => Functor.obj (toQuasicoherent S) (dual E)
local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (dual E)
local notation "P" => projectiveBundle S Eᵛ
local notation "π" => projectiveBundle.projection S Eᵛ
local notation "q₀" => pullback.snd f π
local notation "p₀" => pullback.fst f π
local notation "q" => pullback.fst b f
local notation "p" => pullback.snd b f
local notation "L'" => Functor.obj (InvertibleSheaf.pullback p) L
local notation "w" => IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback b f))
local notation "sectionsBC" => NatTrans.app (pushforwardBaseChange w) L.obj

/-- The morphism of test families induced by a point over the base of the linear system. -/
def completeLinearSystemFamilyMap (g : T ⟶ P) (hg : g ≫ π = b) :
    Limits.pullback b f ⟶ Limits.pullback f π :=
  pullback.lift p (q ≫ g) (by rw [Category.assoc, hg, pullback.condition])

/-- The change of test family leaves the map to the original family unchanged. -/
@[reassoc (attr := simp)]
theorem completeLinearSystemFamilyMap_fst (g : T ⟶ P) (hg : g ≫ π = b) :
    completeLinearSystemFamilyMap E f b g hg ≫ p₀ = p := by
  simp only [completeLinearSystemFamilyMap, pullback.lift_fst]

/-- The change of test family lies over the given point of the complete linear system. -/
@[reassoc (attr := simp)]
theorem completeLinearSystemFamilyMap_snd (g : T ⟶ P) (hg : g ≫ π = b) :
    completeLinearSystemFamilyMap E f b g hg ≫ q₀ = q ≫ g := by
  simp only [completeLinearSystemFamilyMap, pullback.lift_snd]

/-- The map of test families is the ordinary base change map, with the pullback factors exchanged
to match the order in which the tautological evaluation is defined. -/
theorem completeLinearSystemFamilyMap_eq_baseChangeMap (g : T ⟶ P) (hg : g ≫ π = b) :
    completeLinearSystemFamilyMap E f b g hg =
      baseChangeMap f (Over.homMk (V := Over.mk π) (U := Over.mk b) g hg) ≫
        (pullbackSymmetry π f).hom := by
  apply pullback.hom_ext
  · rw [completeLinearSystemFamilyMap_fst, Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact (baseChangeMap_snd f (Over.homMk (V := Over.mk π) (U := Over.mk b) g hg)).symm
  · rw [completeLinearSystemFamilyMap_snd, Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact (baseChangeMap_fst f (Over.homMk (V := Over.mk π) (U := Over.mk b) g hg)).symm

variable (N : InvertibleSheaf T)
  (r : ((QuasicoherentSheaf.pullback b).obj ((toQuasicoherent S).obj (dual E))).obj ⟶ N.obj)

local notation "r'" => eqToHom (Eq.symm (QuasicoherentSheaf.pullback_obj_obj b Q)) ≫ r

private def evaluationOfQuotient : (Scheme.Modules.pullback q).obj N.dual.obj ⟶ (L').obj :=
  ((pullbackPushforwardAdjunction q).homEquiv _ _).symm
    (eqToHom N.dual_obj ≫ (pre (C := T.Modules) r').app (𝟙_ T.Modules) ≫
      (pullbackBidualIso E b).inv ≫ (Scheme.Modules.pullback b).map e.hom ≫ sectionsBC)

variable [Epi r]

local notation "g" => projectiveBundle.classifyingMap b Q N r
local notation "hg" => projectiveBundle.classifyingMap_projection b Q N r
local notation "i" => completeLinearSystemFamilyMap E f b g hg
local notation "hi" => completeLinearSystemFamilyMap_fst E f b g hg
local notation "hw" => CommSq.mk (completeLinearSystemFamilyMap_snd E f b g hg)

private theorem evaluationOfQuotient_imageIdealSheaf :
    (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback q).obj N.dual) L'
      (evaluationOfQuotient E f L e b N r)).imageIdealSheaf =
    (completeLinearSystemZeroIdealSheaf E f L e).comap i := by
  let m : N.dual.obj ≅ (ihom N.obj).obj (𝟙_ T.Modules) := eqToIso N.dual_obj
  let l : N.dual.obj ⟶ (Scheme.Modules.pullback b).obj E.obj :=
    m.hom ≫ (pre (C := T.Modules) r').app (𝟙_ T.Modules) ≫ (pullbackBidualIso E b).inv
  have hψ : (pullbackPushforwardAdjunction q).homEquiv _ _
      (evaluationOfQuotient E f L e b N r) =
      l ≫ (Scheme.Modules.pullback b).map e.hom ≫ sectionsBC := by
    simp only [evaluationOfQuotient, Equiv.apply_symm_apply, l, m, Category.assoc]
    -- The hom of `eqToIso N.dual_obj` reduces to `eqToHom N.dual_obj`.
    rfl
  have hquot : m.hom ≫ (pre (C := T.Modules) r').app (𝟙_ T.Modules) =
      l ≫ (Scheme.Modules.pullback b).map ((evalIso E).hom.hom ≫ eqToHom (dual_obj (dual E))) ≫
        b.pullbackInternalDualComparison (dual E).obj := by
    rw [← pullbackBidualIso_hom]
    simp only [l, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (comap_completeLinearSystemZeroIdealSheaf_classifyingMap_eq E f L e (Over.mk b) N.dual l
    _ hψ r m hquot hi hw).symm

omit [Epi r] in
private theorem exists_iso_of_evaluationOfQuotient_imageIdealSheaf_eq
    (hq : ∀ U, IsIso ((q).app U)) [Mono sectionsBC]
    (M : InvertibleSheaf T) (s : ((QuasicoherentSheaf.pullback b).obj Q).obj ⟶ M.obj)
    (h : (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback q).obj N.dual) L'
      (evaluationOfQuotient E f L e b N r)).imageIdealSheaf =
      (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback q).obj M.dual) L'
        (evaluationOfQuotient E f L e b M s)).imageIdealSheaf)
    (hI : (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback q).obj N.dual) L'
      (evaluationOfQuotient E f L e b N r)).imageIdealSheaf.IsEffectiveCartier) :
    ∃ t : N.obj ≅ M.obj, r ≫ t.hom = s := by
  obtain ⟨j, hj⟩ := InvertibleSheaf.exists_iso_comp_eq_of_imageIdealSheaf_twistedToUnit_eq
    _ _ _ _ _ h hI
  obtain ⟨t, ht⟩ := AlgebraicGeometry.Scheme.Hom.exists_iso_comp_eq_of_pullback_comp_eq
    (pullback.fst b f) hq N.dual M.dual (L').obj _ _ j hj
  simp only [evaluationOfQuotient, Equiv.apply_symm_apply] at ht
  have hM : Mono
      ((pullbackBidualIso E b).inv ≫ (Scheme.Modules.pullback b).map e.hom ≫ sectionsBC) :=
    mono_comp' (IsIso.mono_of_iso _) (mono_comp' (IsIso.mono_of_iso _) inferInstance)
  let s' := eqToHom (QuasicoherentSheaf.pullback_obj_obj b Q).symm ≫ s
  let n : N.dual.obj ≅ (ihom (C := T.Modules) N.obj).obj (𝟙_ T.Modules) := eqToIso N.dual_obj
  let m : M.dual.obj ≅ (ihom (C := T.Modules) M.obj).obj (𝟙_ T.Modules) := eqToIso M.dual_obj
  let j' := n.symm ≪≫ t ≪≫ m
  let F := (Scheme.Modules.pullback b).obj (Q).obj
  let d : F ⟶ N.obj := r'
  let d' : F ⟶ M.obj := s'
  have hdual : j'.hom ≫ (pre (C := T.Modules) s').app (𝟙_ T.Modules) =
      (pre (C := T.Modules) r').app (𝟙_ T.Modules) := by
    have key : t.hom ≫ m.hom ≫ (pre (C := T.Modules) d').app (𝟙_ T.Modules) =
        n.hom ≫ (pre (C := T.Modules) d).app (𝟙_ T.Modules) := by
      apply (cancel_mono ((pullbackBidualIso E b).inv ≫ (Scheme.Modules.pullback b).map e.hom ≫
        sectionsBC)).mp
      -- Match the let-bound dual maps with the comparison built using `eqToHom` in `ht`.
      erw [Category.assoc, Category.assoc]
      exact ht
    have := congrArg (n.inv ≫ ·) key
    -- Write the comparison of the dual maps using the chosen line isomorphism.
    change j'.hom ≫ (pre (C := T.Modules) d').app (𝟙_ T.Modules) =
      (pre (C := T.Modules) d).app (𝟙_ T.Modules)
    simpa only [j', Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc] using this
  have hF : ((Scheme.Modules.pullback b).obj (dual E).obj).IsReflexive := inferInstance
  have : F.IsReflexive := hF
  obtain ⟨v, hv⟩ := eq_of_dual_quotient_comp_iso d d' j' hdual
  let c : F ≅ ((QuasicoherentSheaf.pullback b).obj Q).obj :=
    eqToIso (QuasicoherentSheaf.pullback_obj_obj b Q).symm
  have hv' : c.hom ≫ (r ≫ v.hom) = c.hom ≫ s :=
    (Category.assoc c.hom r v.hom).symm.trans hv
  refine ⟨v, (c.inv_hom_id_assoc _).symm.trans ?_⟩
  exact (congrArg (c.inv ≫ ·) hv').trans (c.inv_hom_id_assoc _)

end Evaluation

section Uniqueness

variable {S X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
  (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj) (b : T ⟶ S)

local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (dual E)
local notation "P" => projectiveBundle S Eᵛ
local notation "π" => projectiveBundle.projection S Eᵛ
local notation "Q" => Functor.obj (toQuasicoherent S) (dual E)
local notation "I" => completeLinearSystemZeroIdealSheaf E f L e
local notation "w" => IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback b f))

private def evaluationQuotient {g : T ⟶ P} (hg : g ≫ π = b) :
    ((QuasicoherentSheaf.pullback b).obj Q).obj ⟶ (projectiveBundle.quotientLine Q g).obj :=
  (QuasicoherentSheaf.pullbackCompιIso b).hom.app Q ≫ projectiveBundle.quotientOfMap Q hg

private instance {g : T ⟶ P} (hg : g ≫ π = b) : Epi (evaluationQuotient E b hg) := by
  unfold evaluationQuotient
  exact epi_comp'
    (@IsIso.epi_of_iso _ _ _ _ _ ((QuasicoherentSheaf.pullbackCompιIso b).app Q).isIso_hom)
    (projectiveBundle.instEpiModulesQuotientOfMap Q hg)

private theorem eq_classifyingMap_evaluationQuotient {g : T ⟶ P} (hg : g ≫ π = b) :
    g = projectiveBundle.classifyingMap b Q (projectiveBundle.quotientLine Q g)
      (evaluationQuotient E b hg) := by
  apply (projectiveBundle.eq_classifyingMap_iff Q hg _ _).mpr
  refine ⟨Iso.refl _, ?_⟩
  let c : ((QuasicoherentSheaf.pullback b).obj Q).obj ≅
      (Scheme.Modules.pullback b).obj (Q).obj := (QuasicoherentSheaf.pullbackCompιIso b).app Q
  -- The two presentations of pullback differ by the comparison isomorphism.
  change _ ≫ 𝟙 _ = c.inv ≫ c.hom ≫ _
  exact (Category.comp_id _).trans (c.inv_hom_id_assoc _).symm

/-- Over an arbitrary test scheme, two points of a complete linear system that cut out the same
effective Cartier divisor are equal if pullback preserves regular functions and the comparison
on sections is injective. -/
theorem eq_of_comap_completeLinearSystemZeroIdealSheaf_eq
    (hq : ∀ U, IsIso ((pullback.fst b f).app U))
    [Mono ((pushforwardBaseChange w).app L.obj)]
    {g g' : T ⟶ P} (hg : g ≫ π = b) (hg' : g' ≫ π = b)
    (hI : ((I).comap (completeLinearSystemFamilyMap E f b g hg)).IsEffectiveCartier)
    (h : (I).comap (completeLinearSystemFamilyMap E f b g hg) =
      (I).comap (completeLinearSystemFamilyMap E f b g' hg')) : g = g' := by
  let N := projectiveBundle.quotientLine Q g
  let M := projectiveBundle.quotientLine Q g'
  let r := evaluationQuotient E b hg
  let s := evaluationQuotient E b hg'
  have : Epi r := inferInstanceAs (Epi (evaluationQuotient E b hg))
  have : Epi s := inferInstanceAs (Epi (evaluationQuotient E b hg'))
  have hr : g = projectiveBundle.classifyingMap b Q N r :=
    eq_classifyingMap_evaluationQuotient E b hg
  have hs : g' = projectiveBundle.classifyingMap b Q M s :=
    eq_classifyingMap_evaluationQuotient E b hg'
  have hrI := evaluationOfQuotient_imageIdealSheaf E f L e b N r
  have hsI := evaluationOfQuotient_imageIdealSheaf E f L e b M s
  have h' : (I).comap (completeLinearSystemFamilyMap E f b
      (projectiveBundle.classifyingMap b Q N r)
      (projectiveBundle.classifyingMap_projection b Q N r)) =
      (I).comap (completeLinearSystemFamilyMap E f b
        (projectiveBundle.classifyingMap b Q M s)
        (projectiveBundle.classifyingMap_projection b Q M s)) := by
    -- The identifying maps depend only on the underlying maps to the projective bundle.
    simpa only [← hr, ← hs] using h
  have hI' : (I).comap (completeLinearSystemFamilyMap E f b
      (projectiveBundle.classifyingMap b Q N r)
      (projectiveBundle.classifyingMap_projection b Q N r))
      |>.IsEffectiveCartier := by
    simpa only [← hr] using hI
  obtain ⟨t, ht⟩ := exists_iso_of_evaluationOfQuotient_imageIdealSheaf_eq E f L e b N r hq M s
    (hrI.trans (h'.trans hsI.symm)) (hrI.symm ▸ hI')
  apply projectiveBundle.eq_of_quotientOfMap_iso Q hg hg' t
  let c := (QuasicoherentSheaf.pullbackCompιIso b).app Q
  exact (cancel_epi c.hom).mp ((Category.assoc _ _ _).symm.trans ht)

end Uniqueness

end TauCeti.AlgebraicGeometry
