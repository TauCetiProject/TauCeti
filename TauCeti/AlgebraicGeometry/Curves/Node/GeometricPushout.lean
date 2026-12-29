/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Blowup
public import TauCeti.AlgebraicGeometry.Limits.GeometricPushout
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Section
import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.GeometricPushout

/-!
# Recovering a nodal curve from its branches

For a nodal curve over a field, blow up its singular subscheme. The inverse image
of the singular subscheme is the branch scheme. The resulting cartesian square
is a geometric pushout by `AlgebraicGeometry.Scheme.isGeometricPushout_branchScheme`.
Thus one can glue maps out of the curve by specifying maps on the blowup and on the
singular subscheme that agree on the branches. On each open of the curve the same
compatibility condition describes regular functions.

The conductor argument for this first theorem applies to self-nodes and does
not require rational branches.

For split nodes, the following presentations use coproducts of copies of `Spec k`.

* `AlgebraicGeometry.Scheme.isGeometricPushout_of_branchSections` uses rational points
  labelling the nodes and branches bijectively and respecting the branch map.
* `AlgebraicGeometry.Scheme.isGeometricPushout_of_pairedSections` uses a bijective labelling
  of the nodes by rational points and two distinct rational lifts at each node.

## References

* The Stacks Project, [Lemma 53.19.4](https://stacks.math.columbia.edu/tag/0C4A).
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131
  (2003), Théorème 5.1.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- Gluing the branches of a nodal curve to its singular subscheme recovers the curve
as a geometric pushout of the blowup and the singular subscheme. -/
theorem isGeometricPushout_branchScheme
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) :
    letI := hnodal.syntomic
    IsGeometricPushout (X.branchSchemeToBlowup k) (X.branchSchemeToSingularLocus k)
      (X.singularLocus k).blowupToBase (X.singularLocus k).subschemeι := by
  let := hnodal.syntomic
  let := X.isFinite_blowupToBase_singularLocus hnodal
  let := X.isModification_blowupToBase_singularLocus hnodal
  let := hnodal.isReduced
  have : IsSchemeTheoreticallyDominant (X.singularLocus k).blowupToBase := .of_isDominant _
  exact (X.singularLocus k).blowupToBase.isGeometricPushout_of_conductor_eq_of_isPullback
    (X.conductor_blowupToBase_singularLocus hnodal) (X.isPullback_branchScheme k).flip

/-- Labelling the nodes and branches bijectively by rational points gives the gluing
square of a split nodal curve. The map between the indexing sets records the node of
each branch. No scheme isomorphisms are required as input. -/
theorem isGeometricPushout_of_branchSections
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) :
    letI := hnodal.syntomic
    ∀ {ι : Type v} {κ : Type w} [Small.{u} ι] [Small.{u} κ] (p : ι → κ)
      (b : ι → (Spec (.of k) ⟶ X.branchScheme k))
      (s : κ → (Spec (.of k) ⟶ (X.singularLocus k).subscheme)),
      (∀ i, b i ≫ X.branchSchemeToSingularLocus k = s (p i)) →
      (∀ j, s j ≫ (X.singularLocus k).subschemeι ≫ (X ↘ Spec (.of k)) = 𝟙 _) →
      Function.Bijective (fun i ↦ b i default) →
      Function.Bijective (fun j ↦ s j default) →
      IsGeometricPushout (Sigma.desc fun i ↦ b i ≫ X.branchSchemeToBlowup k)
        (Sigma.desc fun i ↦ Sigma.ι (fun _ : κ ↦ Spec (.of k)) (p i))
        (X.singularLocus k).blowupToBase (Sigma.desc s ≫ (X.singularLocus k).subschemeι) := by
  let := hnodal.syntomic
  intro ι κ _ _ p b s hbs hs hb he
  let f := (X.singularLocus k).subschemeι ≫ (X ↘ Spec (.of k))
  have : Etale f := X.etale_singularLocus_subschemeι_comp hnodal
  have := X.etale_branchSchemeToSingularLocus hnodal
  have hsec (i : ι) : b i ≫ X.branchSchemeToSingularLocus k ≫ f = 𝟙 _ := by
    rw [← Category.assoc, hbs]
    exact hs _
  have := (f.isIso_sigmaDesc_iff_bijective_of_subsingleton s hs default).mpr he
  have := ((X.branchSchemeToSingularLocus k ≫ f).isIso_sigmaDesc_iff_bijective_of_subsingleton
    b hsec default).mpr hb
  have hi : (Sigma.desc fun i ↦ b i ≫ X.branchSchemeToBlowup k) ≫ 𝟙 _ =
      Sigma.desc b ≫ X.branchSchemeToBlowup k := by
    ext1 i
    simp
  have hj : (Sigma.desc fun i ↦ Sigma.ι (fun _ : κ ↦ Spec (.of k)) (p i)) ≫ Sigma.desc s =
      Sigma.desc b ≫ X.branchSchemeToSingularLocus k := by
    ext1 i
    simp [hbs]
  simpa only [Category.id_comp] using (X.isGeometricPushout_branchScheme hnodal).of_isos_over
    (Sigma.desc b) (𝟙 _) (Sigma.desc s) hi hj

/-- Two distinct rational points on the blowup over each labelled node suffice
to recover the gluing square. The rank-two bound rules out any further branches. -/
theorem isGeometricPushout_of_pairedSections
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) :
    letI := hnodal.syntomic
    ∀ {ι : Type v} [Small.{u} ι]
      (s : ι → (Spec (.of k) ⟶ (X.singularLocus k).subscheme))
      (t : ι × Bool → (Spec (.of k) ⟶ (X.singularLocus k).blowup)),
      (∀ j, s j ≫ (X.singularLocus k).subschemeι ≫ (X ↘ Spec (.of k)) = 𝟙 _) →
      Function.Bijective (fun i ↦ s i default) →
      (∀ i, t (i, false) default ≠ t (i, true) default) →
      (∀ i, s i.1 ≫ (X.singularLocus k).subschemeι =
        t i ≫ (X.singularLocus k).blowupToBase) →
      IsGeometricPushout (Sigma.desc t)
        (Sigma.desc fun i : ι × Bool ↦ Sigma.ι (fun _ : ι ↦ Spec (.of k)) i.1)
        (X.singularLocus k).blowupToBase (Sigma.desc s ≫ (X.singularLocus k).subschemeι) := by
  let := hnodal.syntomic
  intro ι _ s t hs he hd ht
  have H := X.isPullback_branchScheme k
  let b := fun i ↦ H.lift (s i.1) (t i) (ht i)
  have hbt (i) : b i ≫ X.branchSchemeToBlowup k = t i := H.lift_snd _ _ _
  have := X.isFinite_branchSchemeToSingularLocus hnodal
  have := X.etale_branchSchemeToSingularLocus hnodal
  have hb : Function.Bijective (fun i ↦ b i default) := by
    apply (X.branchSchemeToSingularLocus k).bijective_of_finrank_le_natCard _ he
    · intro i
      rw [← Scheme.Hom.comp_apply, show b i ≫ _ = s i.1 from H.lift_fst _ _ _]
    · intro i
      refine Bool.injective_iff.mpr fun h ↦ hd i ?_
      rw [← hbt, ← hbt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
    · intro i
      simp [X.finrank_branchSchemeToSingularLocus hnodal, Nat.card_eq_fintype_card]
  simpa only [hbt] using X.isGeometricPushout_of_branchSections hnodal Prod.fst b s
    (fun _ ↦ H.lift_fst _ _ _) hs hb he

end AlgebraicGeometry.Scheme
