/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization

/-!
# The fold counterexample to cocontinuity of small étale base change

For a nonempty scheme, base change along the fold from two copies does not lift the cover
of the terminal neighbourhood by the two summands. Every point of a nonempty object over
the base has a lift in both summands after base change.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

/-- For a pointed nonempty étale neighbourhood, the projection from its pullback
along the fold cannot factor through either summand. -/
private theorem fold_pullback_snd_not_factors {S : Scheme.{u}} (W : S.Etale) (w : W.left)
    (j : Bool)
    (b : pullback W.hom (Sigma.desc (fun _ : Bool ↦ 𝟙 S)) ⟶ S)
    (hb : pullback.snd W.hom (Sigma.desc (fun _ : Bool ↦ 𝟙 S)) =
      b ≫ Sigma.ι (fun _ : Bool ↦ S) j) : False := by
  -- Lift the point in the summand opposite to `j`.
  have hs : (W.hom ≫ Sigma.ι (fun _ : Bool ↦ S) (!j)) ≫
      Sigma.desc (fun _ : Bool ↦ 𝟙 S) = W.hom := by simp
  let Y : Bool → Scheme.{u} := fun _ ↦ S
  let l := pullback.lift (𝟙 W.left) (W.hom ≫ Sigma.ι Y (!j))
    (by simpa only [Category.id_comp] using hs.symm)
  have heq : W.hom ≫ Sigma.ι Y (!j) = (l ≫ b) ≫ Sigma.ι Y j := by
    rw [Category.assoc, ← hb]
    exact (pullback.lift_snd _ _ _).symm
  -- The putative factorization places the same point in both disjoint summands.
  have hdisjoint : Disjoint (Set.range (Sigma.ι Y (!j))) (Set.range (Sigma.ι Y j)) := by
    simpa only [Scheme.Hom.coe_opensRange] using
      (Opens.coe_disjoint).mpr (disjoint_opensRange_sigmaι Y (!j) j (by cases j <;> decide))
  exact Set.disjoint_left.mp hdisjoint ⟨W.hom w, rfl⟩
    ⟨(l ≫ b) w, by rw [← Scheme.Hom.comp_apply, ← heq, Scheme.Hom.comp_apply]⟩

/-- Base change along the fold from two copies of a nonempty scheme is not cocontinuous
for the small étale topologies. -/
theorem not_isCocontinuous_smallEtaleBaseChange_fold (S : Scheme.{u}) [Nonempty S] :
    ¬ (Sigma.desc (fun _ : Bool ↦ 𝟙 S)).smallEtaleBaseChange.IsCocontinuous
      (smallEtaleTopology S) (smallEtaleTopology (∐ fun _ : Bool ↦ S)) := by
  classical
  let Y : Bool → Scheme.{u} := fun _ ↦ S
  let T := ∐ Y
  let f : T ⟶ S := Sigma.desc (fun _ : Bool ↦ 𝟙 S)
  let i := Etale.sigmaInclusion Y
  let c := f.smallEtaleBaseChangeObjIdIso
  let R := Sieve.ofArrows (fun j ↦ Etale.mk (Sigma.ι Y j)) i
  have hR : R ∈ smallEtaleTopology T (Etale.mk (𝟙 T)) := by
    apply (ofArrows_mem_smallEtaleTopology_iff i).mpr
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, i, Etale.sigmaInclusion_left]
    exact iff_true_intro ((sigmaOpenCover Y).exists_eq z)
  intro hc
  have h := f.smallEtaleBaseChange.cover_lift (smallEtaleTopology S) (smallEtaleTopology T)
    ((smallEtaleTopology T).pullback_stable c.hom hR)
  obtain ⟨W, a, w, ha, _⟩ := (mem_smallEtaleTopology_iff _).mp h
    (Classical.choice (inferInstance : Nonempty S))
  have ha' : R (f.smallEtaleBaseChange.map a ≫ c.hom) := by
    simpa only [Sieve.functorPullback_apply, Presieve.functorPullback_mem,
      Sieve.pullback_apply] using ha
  obtain ⟨j, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ha'
  -- Project the factorization to schemes and identify the projection to the fold source.
  have heq : (f.smallEtaleBaseChange.map a).left ≫ pullback.snd (𝟙 S) f =
      b.left ≫ Sigma.ι Y j := by
    have hleft := congrArg (fun (g : f.smallEtaleBaseChange.obj W ⟶ Etale.mk (𝟙 T)) ↦ g.left) hb
    have hcomp₁ : (f.smallEtaleBaseChange.map a ≫ c.hom).left =
        (f.smallEtaleBaseChange.map a).left ≫ c.hom.left :=
      MorphismProperty.Comma.comp_left (f.smallEtaleBaseChange.map a) c.hom
    have hcomp₂ : (b ≫ i j).left = b.left ≫ (i j).left :=
      MorphismProperty.Comma.comp_left b (i j)
    rw [hcomp₁, hcomp₂] at hleft
    simp only [c, Hom.smallEtaleBaseChangeObjIdIso_hom_left, i, Etale.sigmaInclusion_left] at hleft
    exact hleft
  exact fold_pullback_snd_not_factors W w j b.left
    ((f.smallEtaleBaseChange_map_left_snd a).symm.trans heq)

end AlgebraicGeometry.Scheme
