/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Sheaves
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Thickening

/-!
# Opens on which an étale sheaf is locally constant

Let `F` be an étale sheaf on a scheme `X` with values in a category `A`, and `P` a property of
objects of `A`. The opens `U` of `X` such that `F|_U` is locally constant with values in `P` are
stable under passage to smaller opens
(`CategoryTheory.Sheaf.IsLocallyConstantIn.smallEtalePullback_ι_of_le`) and under arbitrary unions
(`CategoryTheory.Sheaf.isLocallyConstantIn_smallEtalePullback_iSup_ι_iff`), so there is a largest
one.

If the inverse image of `F` along an immersion `f : Z ⟶ X` is locally constant, then `F` is locally
constant on every open of `X` contained in the image of `f`
(`CategoryTheory.Sheaf.IsLocallyConstantIn.smallEtalePullback_ι_of_subset_range`). The scheme
structure of `Z` plays no role: over such an open `U`, the immersion `f` restricts to a thickening
of `U`, and étale sheaves do not see thickenings.

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme TauCeti.AlgebraicGeometry

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {A : Type*} [Category* A]
  [∀ X : Scheme.{u}, HasWeakSheafify (smallEtaleTopology X) A]
  {F : Sheaf (smallEtaleTopology X) A} {P : ObjectProperty A}

/-- A sheaf locally constant on an open `V` is locally constant on every open `U ≤ V`. -/
theorem IsLocallyConstantIn.smallEtalePullback_ι_of_le {U V : X.Opens}
    (hF : ((V.ι.smallEtalePullback A).obj F).IsLocallyConstantIn (smallEtaleTopology V) P)
    (hUV : U ≤ V) :
    ((U.ι.smallEtalePullback A).obj F).IsLocallyConstantIn (smallEtaleTopology U) P :=
  (hF.smallEtalePullback (X.homOfLE hUV)).of_iso
    (((Hom.smallEtalePullbackComp (X.homOfLE hUV) V.ι A).app F).symm ≪≫
      (Hom.smallEtalePullbackCongr (X.homOfLE_ι hUV) A).app F)

/-- A sheaf is locally constant on a union of opens if and only if it is locally constant on each of
them. -/
theorem isLocallyConstantIn_smallEtalePullback_iSup_ι_iff {ι : Type*} (U : ι → X.Opens) :
    (((⨆ i, U i).ι.smallEtalePullback A).obj F).IsLocallyConstantIn (smallEtaleTopology _) P ↔
      ∀ i, (((U i).ι.smallEtalePullback A).obj F).IsLocallyConstantIn (smallEtaleTopology _) P := by
  refine ⟨fun h i ↦ h.smallEtalePullback_ι_of_le (le_iSup U i), fun h ↦ ?_⟩
  refine (isLocallyConstantIn_smallEtaleTopology_iff_of_etaleCover _ P
    (fun i ↦ X.homOfLE (le_iSup U i)) (Set.eq_univ_of_forall fun x ↦ ?_)).2 fun i ↦
      (h i).of_iso (((Hom.smallEtalePullbackCongr (X.homOfLE_ι (le_iSup U i)) A).app F).symm ≪≫
        (Hom.smallEtalePullbackComp (X.homOfLE (le_iSup U i)) (⨆ i, U i).ι A).app F)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 x.property
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  rw [← Hom.coe_opensRange, Scheme.opensRange_homOfLE]
  exact hi

/-- If the inverse image of `F` along an immersion `f : Z ⟶ X` is locally constant, then `F` is
locally constant on every open of `X` contained in the image of `f`. -/
theorem IsLocallyConstantIn.smallEtalePullback_ι_of_subset_range {Z : Scheme.{u}} {f : Z ⟶ X}
    [IsImmersion f] [(f.smallEtalePushforward A).IsRightAdjoint]
    (hF : ((f.smallEtalePullback A).obj F).IsLocallyConstantIn _ P)
    {U : X.Opens} (hU : (U : Set X) ⊆ Set.range f) :
    ((U.ι.smallEtalePullback A).obj F).IsLocallyConstantIn (smallEtaleTopology U) P := by
  let p : pullback f U.ι ⟶ U := pullback.snd f U.ι
  have hp : Function.Surjective p := by
    rw [← Set.range_eq_univ, Pullback.range_snd, Set.eq_univ_iff_forall]
    exact fun x ↦ hU x.property
  have : IsClosedImmersion p :=
    .of_isPreimmersion p (hp.range_eq ▸ isClosed_univ)
  have : IsThickening p := { surj := hp }
  exact (isLocallyConstantIn_smallEtalePullback_iff p P _).1
    ((hF.smallEtalePullback (pullback.fst f U.ι)).of_iso ((Hom.smallEtalePullbackSquareIso f U.ι p
      (pullback.fst f U.ι) A pullback.condition.symm).app F).symm)

end CategoryTheory.Sheaf
