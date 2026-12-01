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
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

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
  have hT : T ∈ smallEtaleTopology S U := R.cohomologyPresheaf_equalizerSieve_zero_mem n x
  choose V f y hV hf hy using (mem_smallEtaleTopology_iff_isAffine T).mp hT
  have hs : Set.univ ⊆ ⋃ z, Set.range (f z).left := fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, y z, hy z⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ Set.range (f z).left)
    (fun z ↦ (f z).left.isOpenMap.isOpen_range) hs
  have hcover : ⋃ (i : t), Set.range (f i).left = Set.univ := by
    ext z
    constructor
    · exact fun _ ↦ Set.mem_univ _
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hz)
      obtain ⟨hit, hz⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨⟨i, hit⟩, hz⟩
  let V' (i : t) := V i
  have (i : t) : IsAffine (V' i).left := hV i
  refine ⟨Etale.sigma V', Etale.sigmaDesc V' fun i ↦ f i, inferInstance,
    Etale.surjective_sigmaDesc_left V' _ hcover,
    R.cohomologyPresheaf_eq_zero_of_isLimit_restrictions n (Etale.sigmaι V')
      (Etale.isLimitSectionsSigma V') _ fun i ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Etale.sigmaι_sigmaDesc]
  simpa [T, Presheaf.equalizerSieve_apply] using hf i

end CategoryTheory.Sheaf
