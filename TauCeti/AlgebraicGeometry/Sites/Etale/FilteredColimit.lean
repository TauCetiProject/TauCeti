/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FilteredColimit

import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Product
import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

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

namespace AlgebraicGeometry.Scheme

universe w w' u

/-- The quasi-compact quasi-separated objects and their finite affine-source
covers give a finite Čech basis for small étale cohomology. -/
theorem isFiniteCechBasis_smallEtaleTopology (S : Scheme.{u}) :
    IsFiniteCechBasis (smallEtaleTopology S)
      (fun (U : S.Etale) ↦ CompactSpace U.left ∧ QuasiSeparatedSpace U.left)
      (fun U ↦ {E | Finite E.I₀ ∧ (∀ i, IsAffine (E.X i).left) ∧
        E.sieve₀ ∈ smallEtaleTopology S U}) where
  finite {_} _ {_} hE := hE.1
  sieve₀_mem {_} _ {_} hE := hE.2.2
  hasWidePullback _ _ _ _ _ := inferInstance
  widePullback_mem {_} hU {E} hE _ a _ := by
    have := hU.1
    have := hU.2
    refine Etale.qcqs_widePullback _ fun i ↦ ?_
    have : IsAffine (E.X (a i)).left := hE.2.1 (a i)
    exact ⟨inferInstance, inferInstance⟩
  exists_sieve₀_le {_} hU {_} hR := by
    have := hU.1
    obtain ⟨E, hfin, haff, hcover, hle⟩ :=
      exists_finite_preZeroHypercover_le_of_mem_smallEtaleTopology hR
    exact ⟨E, ⟨hfin, haff, hcover⟩, hle⟩

variable {S : Scheme.{u}}

/-- Cohomology on a quasi-compact quasi-separated object of the small étale
site commutes with essentially small filtered colimits of abelian sheaves. -/
theorem Etale.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation
    (U : S.Etale) [CompactSpace U.left] [QuasiSeparatedSpace U.left] (n : ℕ)
    (I : Type w) [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.cohomologyPresheafFunctor (smallEtaleTopology S) n ⋙
      (CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (op U)) := by
  have h := S.isFiniteCechBasis_smallEtaleTopology
  exact h.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation
    ⟨inferInstance, inferInstance⟩ n I

/-- Étale cohomology of a quasi-compact quasi-separated scheme commutes with
essentially small filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_smallEtale_functorH (S : Scheme.{u}) [CompactSpace S]
    [QuasiSeparatedSpace S] (n : ℕ) (I : Type w) [Category.{w'} I]
    [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH (smallEtaleTopology S) n) :=
  S.isFiniteCechBasis_smallEtaleTopology.preservesColimitsOfShape_functorH
    (Etale.mkIdTerminal S) ⟨inferInstanceAs (CompactSpace S),
      inferInstanceAs (QuasiSeparatedSpace S)⟩ n I

end AlgebraicGeometry.Scheme
