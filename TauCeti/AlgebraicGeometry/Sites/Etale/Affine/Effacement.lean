/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.CategoryTheory.Sites.SheafCohomology.DisjointSections
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization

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

namespace CategoryTheory.InjectiveResolution

open AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}}

private theorem exists_affine_etale_mem_over_point {U : S.Etale} (T : Sieve U)
    (hT : T ∈ smallEtaleTopology S U) (z : U.left) :
    ∃ (W : S.Etale) (f : W ⟶ U) (w : W.left), IsAffine W.left ∧ T f ∧ f.left w = z := by
  obtain ⟨V, f, v, hf, rfl⟩ := (mem_smallEtaleTopology_iff T).mp hT z
  obtain ⟨i, w, hw⟩ := V.left.affineCover.exists_eq v
  let q : V.left.affineCover.X i ⟶ V.left := V.left.affineCover.f i
  have : IsOpenImmersion q := V.left.affineCover.map_prop i
  have : Etale (q ≫ V.hom) := inferInstance
  let k : Etale.mk (q ≫ V.hom) ⟶ V := MorphismProperty.Over.homMk q rfl
  refine ⟨_, k ≫ f, w, ?_, T.downward_closed hf k, ?_⟩
  · exact inferInstanceAs (IsAffine (V.left.affineCover.X i))
  · have hcomp : (k ≫ f).left = q ≫ f.left :=
      MorphismProperty.Comma.comp_left k f
    exact (congrArg (fun g : V.left.affineCover.X i ⟶ U.left ↦ g w) hcomp).trans
      ((Scheme.Hom.comp_apply q f.left w).trans (congrArg f.left hw))

section Sigma

variable {ι : Type u} {U : S.Etale} {V : ι → S.Etale} (f : ∀ i, V i ⟶ U)

private abbrev sigmaStructureHom : (∐ fun i ↦ (V i).left) ⟶ S :=
  Sigma.desc (fun i ↦ (f i).left) ≫ U.hom

private abbrev sigmaRestrictionInclusion [Etale (sigmaStructureHom f)] (i : ι) :
    V i ⟶ Etale.mk (sigmaStructureHom f) :=
  MorphismProperty.Over.homMk (Sigma.ι (fun j ↦ (V j).left) i)
    ((Sigma.ι_comp_desc_assoc (fun j ↦ (f j).left) i U.hom).trans
      (MorphismProperty.Over.w (f i)))

private theorem sigmaRestrictionInclusion_left [Etale (sigmaStructureHom f)] (i : ι) :
    (sigmaRestrictionInclusion f i).left = Sigma.ι (fun j ↦ (V j).left) i :=
  rfl

private def isLimitSigmaRestrictions [Etale (sigmaStructureHom f)]
    (G : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}) :
    IsLimit (Fan.mk (G.obj.obj (op (Etale.mk (sigmaStructureHom f))))
      (fun i ↦ G.obj.map (sigmaRestrictionInclusion f i).op)) := by
  let W (i : ι) := (V i).left
  let j := sigmaRestrictionInclusion f
  have (i : ι) : Mono (j i).left := by
    rw [sigmaRestrictionInclusion_left]
    exact @IsOpenImmersion.mono _ _ (Sigma.ι W i) ((sigmaOpenCover W).map_prop i)
  apply Scheme.Etale.isLimitSectionsDisjointCover
  · ext z
    rw [Set.mem_iUnion]
    exact iff_true_intro ((sigmaOpenCover W).exists_eq z)
  · intro i j hij
    rw [sigmaRestrictionInclusion_left, sigmaRestrictionInclusion_left]
    have hd : Disjoint (Set.range (Sigma.ι W i)) (Set.range (Sigma.ι W j)) := by
      simpa only [Scheme.Hom.coe_opensRange] using
        (TopologicalSpace.Opens.coe_disjoint).mpr
          (AlgebraicGeometry.disjoint_opensRange_sigmaι W i j hij)
    exact hd

private theorem exists_affine_sigma_restrictions [Finite ι] (hV : ∀ i, IsAffine (V i).left)
    (hcover : ⋃ i, Set.range (f i).left = Set.univ) :
    ∃ (W : S.Etale) (k : W ⟶ U) (j : ∀ i, V i ⟶ W),
      IsAffine W.left ∧ Surjective k.left ∧ (∀ i, j i ≫ k = f i) ∧
        (∀ G : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u},
          Nonempty (IsLimit (Fan.mk (G.obj.obj (op W)) (fun i ↦ G.obj.map (j i).op)))) := by
  let W (i : ι) := (V i).left
  let q : (∐ W) ⟶ U.left := Sigma.desc (fun i ↦ (f i).left)
  have : IsZariskiLocalAtSource (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
  have : Etale q := IsZariskiLocalAtSource.sigmaDesc (P := @AlgebraicGeometry.Etale) (fun i ↦
    inferInstanceAs (Etale (f i).left))
  have : Etale (sigmaStructureHom f) := inferInstanceAs (Etale (q ≫ U.hom))
  let k : Etale.mk (sigmaStructureHom f) ⟶ U := MorphismProperty.Over.homMk q rfl
  let j := sigmaRestrictionInclusion f
  refine ⟨_, k, j, inferInstanceAs (IsAffine (∐ W)),
    Surjective.sigmaDesc_of_union_range_eq_univ hcover, ?_,
    fun G ↦ ⟨isLimitSigmaRestrictions f G⟩⟩
  intro i
  exact MorphismProperty.Over.Hom.ext (Sigma.ι_comp_desc _ i)

end Sigma

/-- Every positive cohomology class on a quasi-compact object of the small étale site
is killed by one surjective étale map with affine source. -/
theorem exists_affine_surjective_etale_restriction_eq_zero
    {F : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}} (R : InjectiveResolution F)
    {U : S.Etale} [CompactSpace U.left] (n : ℕ)
    (x : (F.cohomologyPresheaf (n + 1)).obj (op U)) :
    ∃ (W : S.Etale) (f : W ⟶ U), IsAffine W.left ∧ Surjective f.left ∧
      (F.cohomologyPresheaf (n + 1)).map f.op x = 0 := by
  classical
  let T := Presheaf.equalizerSieve x 0
  have hT : T ∈ smallEtaleTopology S U := R.cohomologyPresheaf_equalizerSieve_zero_mem n x
  choose V f y hV hf hy using exists_affine_etale_mem_over_point T hT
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
  obtain ⟨W, k, j, hW, hk, hj, hsections⟩ :=
    exists_affine_sigma_restrictions (fun (i : t) ↦ f i) (fun i ↦ hV i) hcover
  refine ⟨W, k, hW, hk, R.cohomologyPresheaf_eq_zero_of_isLimit_restrictions n j
    (fun G ↦ (hsections G).some) _ ?_⟩
  intro i
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hj]
  simpa [T, Presheaf.equalizerSieve] using hf i

end CategoryTheory.InjectiveResolution
