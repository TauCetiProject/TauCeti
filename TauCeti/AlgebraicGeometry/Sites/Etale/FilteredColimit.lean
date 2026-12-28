/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FilteredColimit

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.CategoryTheory.Limits.Shapes.WidePullback.Basic

/-!
# Filtered colimits in small étale cohomology

Cohomology over a quasi-compact quasi-separated object of the small étale site
commutes with filtered colimits of abelian sheaves. The finite Čech basis
criterion applies because covering sieves admit finite affine-source
refinements and their iterated fibre products are quasi-compact and
quasi-separated. The ambient scheme can be arbitrary.

See the Stacks Project, Lemma 21.16.1 (Tag 0739) and Section 59.51 (Tag 03Q4).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory
open TauCeti.CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Etale

universe w w' u

variable {S : Scheme.{u}}

private theorem qcqs_widePullback {U : S.Etale} [CompactSpace U.left]
    [QuasiSeparatedSpace U.left] {ι : Type} [Finite ι] {V : ι → S.Etale}
    (f : ∀ i, V i ⟶ U) (hV : ∀ i, IsAffine (V i).left)
    [HasWidePullback U V f] :
    CompactSpace (widePullback U V f).left ∧ QuasiSeparatedSpace (widePullback U V f).left := by
  let L := Etale.forget S ⋙ CategoryTheory.Over.forget S
  let Q : MorphismProperty Scheme.{u} := @QuasiCompact ⊓ @QuasiSeparated
  have : Q.IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : Q.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  let P := Q.inverseImage L
  have : P.IsMultiplicative := inferInstanceAs (Q.inverseImage L).IsMultiplicative
  have : P.IsStableUnderBaseChange :=
    ⟨fun sq hg ↦ Q.of_isPullback (sq.map L) hg⟩
  let e : PEmpty ↪ ι := ⟨PEmpty.elim, fun x ↦ x.elim⟩
  let b := WidePullback.base (fun i ↦ f (e i))
  have hb : IsIso b := by
    refine ⟨WidePullback.lift (𝟙 U) (fun i ↦ i.elim) (fun i ↦ i.elim), ?_, ?_⟩
    · apply WidePullback.hom_ext
      · intro i
        exact i.elim
      · simp [b]
    · simp [b]
  have hP : P (WidePullback.base f) := by
    rw [← widePullbackMapOfFun_base f e]
    refine P.comp_mem _ _ (widePullbackMapOfFun_mem_of_injective P f e fun i _ ↦ ?_)
      (P.of_isIso b)
    have : IsAffine (V i).left := hV i
    exact ⟨inferInstanceAs (QuasiCompact (f i).left),
      (quasiSeparated_iff_quasiSeparatedSpace (f i).left).mpr inferInstance⟩
  have : QuasiCompact (WidePullback.base f).left := hP.1
  have : QuasiSeparated (WidePullback.base f).left := hP.2
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (WidePullback.base f).left,
    quasiSeparatedSpace_of_quasiSeparated (WidePullback.base f).left⟩

/-- The quasi-compact quasi-separated objects and their finite affine-source
covers give a finite Čech basis for small étale cohomology. -/
private theorem isFiniteCechBasis (S : Scheme.{u}) :
    IsFiniteCechBasis (smallEtaleTopology S)
      (fun (U : S.Etale) ↦ CompactSpace U.left ∧ QuasiSeparatedSpace U.left)
      (fun U ↦ {E | Finite E.I₀ ∧ (∀ i, IsAffine (E.X i).left) ∧
        E.sieve₀ ∈ smallEtaleTopology S U}) where
  finite {_} _ {_} hE := hE.1
  sieve₀_mem {_} _ {_} hE := hE.2.2
  hasWidePullback _ _ _ _ _ := inferInstance
  widePullback_mem {_} hU {_} hE _ a _ := by
    have := hU.1
    have := hU.2
    exact qcqs_widePullback _ (fun i ↦ hE.2.1 (a i))
  exists_sieve₀_le {_} hU {_} hR := by
    have := hU.1
    obtain ⟨E, hfin, haff, hcover, hle⟩ :=
      exists_finite_preZeroHypercover_le_of_mem_smallEtaleTopology hR
    exact ⟨E, ⟨hfin, haff, hcover⟩, hle⟩

/-- Cohomology on a quasi-compact quasi-separated object of the small étale
site commutes with essentially small filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation
    (U : S.Etale) [CompactSpace U.left] [QuasiSeparatedSpace U.left] (n : ℕ)
    (I : Type w) [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.cohomologyPresheafFunctor (smallEtaleTopology S) n ⋙
      (CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (op U)) :=
  (isFiniteCechBasis S).preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation
    ⟨inferInstance, inferInstance⟩ n I

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme

/-- Étale cohomology of a quasi-compact quasi-separated scheme commutes with
essentially small filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_smallEtale_functorH (S : Scheme.{u}) [CompactSpace S]
    [QuasiSeparatedSpace S] (n : ℕ) (I : Type w) [Category.{w'} I]
    [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH (smallEtaleTopology S) n) :=
  (Etale.isFiniteCechBasis S).preservesColimitsOfShape_functorH
    (Etale.mkIdTerminal S) ⟨inferInstanceAs (CompactSpace S),
      inferInstanceAs (QuasiSeparatedSpace S)⟩ n I

end AlgebraicGeometry.Scheme
