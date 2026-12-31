/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.CategoryTheory.Sites.SheafCohomology.DisjointSections
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.CategoryTheory.Sites.SheafCohomology.LocalVanishing

/-!
# Local effacement on the small étale site

Every positive cohomology class on a quasi-compact object of the small étale site
vanishes after restriction to a single surjective étale map with affine source.
First refine a covering sieve that kills the class by affine objects. The
target is quasi-compact, so finitely many of their open images suffice.
Restrictions to the pieces of their coproduct detect zero cohomology classes.

This is the local step in the proof of Stacks Project, Theorem 59.22.4 (tag 03P2).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

open AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}}

/-- Every positive cohomology class on a quasi-compact object of the small étale site
is killed by one surjective étale map with affine source. -/
theorem exists_affine_surjective_etale_restriction_eq_zero
    (F : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}) {U : S.Etale} [CompactSpace U.left]
    (n : ℕ) (x : (F.cohomologyPresheaf (n + 1)).obj (op U)) :
    ∃ (W : S.Etale) (f : W ⟶ U), IsAffine W.left ∧ Surjective f.left ∧
      (F.cohomologyPresheaf (n + 1)).map f.op x = 0 := by
  classical
  let R := injectiveResolution F
  let T := Presheaf.equalizerSieve x 0
  have hT : T ∈ smallEtaleTopology S U := F.cohomologyPresheaf_equalizerSieve_zero_mem n x
  obtain ⟨E, hfinite, hA, hE, hle⟩ :=
    exists_finite_preZeroHypercover_le_of_mem_smallEtaleTopology hT
  have (i : E.I₀) : IsAffine (E.X i).left := hA i
  refine ⟨∐ E.X, Sigma.desc E.f, inferInstance,
    Etale.surjective_sigmaDesc_left E.X E.f ((ofArrows_mem_smallEtaleTopology_iff E.f).mp hE),
    R.cohomologyPresheaf_eq_zero_of_isLimit_restrictions n (Sigma.ι E.X)
      (Etale.isLimitSectionsSigma E.X) _ fun i ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Sigma.ι_comp_desc]
  simpa [T, Presheaf.equalizerSieve_apply] using hle _ (E.sieve₀_f i)

end CategoryTheory.Sheaf
