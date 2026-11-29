/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import TauCeti.CategoryTheory.Sites.SheafCohomology.DisjointSections
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization

/-!
# Local effacement on the small étale site

Every positive cohomology class on an affine object of the small étale site
vanishes after restriction to a single surjective étale map with affine source.
First refine a covering sieve that kills the class by affine objects. The
affine target is quasi-compact, so finitely many of their open images suffice.
Restrictions to the pieces of their coproduct detect zero cohomology classes.

This is the local step in the proof of Stacks Project, Theorem 59.22.4 (tag 03P2).
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Etale

universe u

variable {S : Scheme.{u}}

/-- The abelian small étale sheaf category admits `u`-small Ext groups for a scheme in
universe `u`. -/
theorem hasExtSmallEtale (S : Scheme.{u}) :
    HasExt.{u} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}) :=
  have h : IsGrothendieckAbelian.{u} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology S AddCommGrpCat.{u}
  @hasExt_of_enoughInjectives _ _ _ h.locallySmall (by infer_instance)

attribute [local instance] hasExtSmallEtale

/-- Every positive cohomology class on an affine object of the small étale site
is killed by one surjective étale map with affine source. -/
theorem exists_affine_surjective_restriction_eq_zero
    {F : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}} (R : InjectiveResolution F)
    {U : S.Etale} [IsAffine U.left] (n : ℕ)
    (x : (F.cohomologyPresheaf (n + 1)).obj (op U)) :
    ∃ (W : S.Etale) (f : W ⟶ U), IsAffine W.left ∧ Surjective f.left ∧
      (F.cohomologyPresheaf (n + 1)).map f.op x = 0 := by
  classical
  let T := Presheaf.equalizerSieve x 0
  have hT : T ∈ smallEtaleTopology S U := R.cohomologyPresheaf_equalizerSieve_zero_mem n x
  have hpoint (z : U.left) : ∃ (W : S.Etale) (f : W ⟶ U) (w : W.left),
      IsAffine W.left ∧ T f ∧ f.left w = z := by
    obtain ⟨V, f, v, hf, rfl⟩ := (mem_smallEtaleTopology_iff T).mp hT z
    obtain ⟨i, w, hw⟩ := V.left.affineCover.exists_eq v
    let q : V.left.affineCover.X i ⟶ V.left := V.left.affineCover.f i
    have : IsOpenImmersion q := V.left.affineCover.map_prop i
    have : Etale (q ≫ V.hom) := inferInstance
    let k : Etale.mk (q ≫ V.hom) ⟶ V := MorphismProperty.Over.homMk q rfl
    refine ⟨_, k ≫ f, w, ?_, T.downward_closed hf k, ?_⟩
    · exact inferInstanceAs (IsAffine (V.left.affineCover.X i))
    · change f.left (q w) = f.left v
      exact congrArg f.left hw
  choose V f y hV hf hy using hpoint
  have hs : Set.univ ⊆ ⋃ z, Set.range (f z).left := fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, y z, hy z⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ Set.range (f z).left)
    (fun z ↦ (f z).left.isOpenMap.isOpen_range) hs
  let W (i : t) := (V i).left
  let q : (∐ W) ⟶ U.left := Sigma.desc (fun i ↦ (f i).left)
  have : IsZariskiLocalAtSource (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
  have : Etale q := IsZariskiLocalAtSource.sigmaDesc (P := @AlgebraicGeometry.Etale) (fun i : t ↦
    inferInstanceAs (Etale (f i).left))
  let g : (∐ W) ⟶ S := q ≫ U.hom
  have : Etale g := inferInstanceAs (Etale (q ≫ U.hom))
  let k : Etale.mk g ⟶ U := MorphismProperty.Over.homMk q rfl
  have hW (i : t) : IsAffine (W i) := hV i
  refine ⟨_, k, inferInstanceAs (IsAffine (∐ W)), ?_, ?_⟩
  · apply Surjective.sigmaDesc_of_union_range_eq_univ
    ext z
    constructor
    · exact fun _ ↦ Set.mem_univ _
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hz)
      obtain ⟨hit, hz⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨⟨i, hit⟩, hz⟩
  · let j (i : t) : V i ⟶ Etale.mk g :=
      MorphismProperty.Over.homMk (Sigma.ι W i) (by
        -- The structure map of the coproduct object is its map to `U`, followed by `U.hom`.
        change Sigma.ι W i ≫ Sigma.desc (fun j : t ↦ (f j).left) ≫ U.hom = (V i).hom
        rw [Sigma.ι_comp_desc_assoc]
        exact MorphismProperty.Over.w (f i))
    have hj (i : t) : j i ≫ k = f i := by
      apply MorphismProperty.Over.Hom.ext
      exact Sigma.ι_comp_desc _ i
    have (i : t) : Mono (j i).left :=
      @IsOpenImmersion.mono _ _ (Sigma.ι W i) ((sigmaOpenCover W).map_prop i)
    refine R.cohomologyPresheaf_eq_zero_of_isLimit_restrictions n j (fun G ↦ ?_) _ fun i ↦ ?_
    · apply isLimitSectionsDisjointCover
      · ext z
        rw [Set.mem_iUnion]
        exact iff_true_intro ((sigmaOpenCover W).exists_eq z)
      · intro i j hij
        -- The underlying maps of these site arrows are the coproduct inclusions.
        change Disjoint (Set.range (Sigma.ι W i)) (Set.range (Sigma.ι W j))
        simpa only [Scheme.Hom.coe_opensRange] using
          (TopologicalSpace.Opens.coe_disjoint).mpr
            (AlgebraicGeometry.disjoint_opensRange_sigmaι W i j hij)
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hj]
      simpa [T, Presheaf.equalizerSieve] using hf i

end AlgebraicGeometry.Scheme.Etale
