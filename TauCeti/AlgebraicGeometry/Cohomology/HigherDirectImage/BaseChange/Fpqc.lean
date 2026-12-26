/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Comp
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Higher direct images on a flat cover of the base

Let `f : X ⟶ Y` be quasi-compact and quasi-separated, `M` a quasi-coherent module on `X`, and
`gᵢ : Yᵢ ⟶ Y` a jointly surjective family of flat morphisms. Write `fᵢ : Xᵢ ⟶ Yᵢ` for the base
changes of `f` and `Mᵢ` for the pullbacks of `M`. By flat base change `R^q fᵢ_* Mᵢ` is the pullback
of `R^q f_* M`. So properties of `R^q f_* M` can be checked on the cover. The results are in the
namespace `AlgebraicGeometry.Scheme.Hom`:

* `isZero_higherDirectImage_iff_of_flat_of_jointlySurjective`: the module `R^q f_* M` is zero if and
  only if every `R^q fᵢ_* Mᵢ` is;
* `higherDirectImageCommutesWithBaseChange_iff_of_flat_of_jointlySurjective`: the formation of
  `R^q f_* M` commutes with every base change `Y' ⟶ Y`, flat or not, if and only if the same holds
  for every `R^q fᵢ_* Mᵢ`;
* `isFiniteLocallyFree_higherDirectImage_iff_of_fpqc` and
  `isVectorBundleOfRank_higherDirectImage_iff_of_fpqc`: if the `gᵢ` generate an fpqc covering, then
  `R^q f_* M` is finite locally free, or a vector bundle of rank `r`, if and only if every
  `R^q fᵢ_* Mᵢ` is.

## References

* [Stacks Project, Lemma 30.5.2 (Tag 02KH)](https://stacks.math.columbia.edu/tag/02KH), for flat
  base change.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe v u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (M : X.Modules) [M.IsQuasicoherent] (q : ℕ)
  {ι : Type v} {X₁ Y₁ : ι → Scheme.{u}} {g' : ∀ i, X₁ i ⟶ X} {f₁ : ∀ i, X₁ i ⟶ Y₁ i}
  {g : ∀ i, Y₁ i ⟶ Y} (H : ∀ i, IsPullback (g' i) (f₁ i) f (g i)) [∀ i, Flat (g i)]

include H

section JointlySurjective

variable (hg : ∀ y, ∃ i, y ∈ Set.range (g i))

include hg

/-- A higher direct image of a quasi-coherent module along a quasi-compact and quasi-separated
morphism vanishes if and only if it vanishes after base change to each member of a jointly
surjective family of flat morphisms to the base. -/
theorem isZero_higherDirectImage_iff_of_flat_of_jointlySurjective :
    IsZero ((f.higherDirectImage q).obj M) ↔
      ∀ i, IsZero (((f₁ i).higherDirectImage q).obj ((Modules.pullback (g' i)).obj M)) := by
  have hiso (i : ι) := (H i).isIso_higherDirectImageBaseChange_app q M
  rw [(Modules.jointlyFaithful_pullback_of_flat g hg).jointlyReflectsIsomorphisms.isZero_iff]
  exact forall_congr' fun i ↦ (asIso ((higherDirectImageBaseChange (H i).w q).app M)).isZero_iff

/-- **Commutation with base change can be checked on a flat cover.** For a quasi-coherent module `M`
and a quasi-compact and quasi-separated morphism `f`, the formation of `R^q f_* M` commutes with
every base change `Y' ⟶ Y`, flat or not, if and only if this holds after base change to each member
of a jointly surjective family of flat morphisms to `Y`. -/
theorem higherDirectImageCommutesWithBaseChange_iff_of_flat_of_jointlySurjective :
    f.HigherDirectImageCommutesWithBaseChange M q ↔
      ∀ i, (f₁ i).HigherDirectImageCommutesWithBaseChange ((Modules.pullback (g' i)).obj M) q := by
  refine ⟨fun h i ↦ h.of_isPullback (H i), fun h ↦
    (f.higherDirectImageCommutesWithBaseChange_iff M q).2 fun X' Y' l' f' l K ↦ ?_⟩
  have : QuasiCompact f' := MorphismProperty.of_isPullback K ‹_›
  have : QuasiSeparated f' := MorphismProperty.of_isPullback K ‹_›
  -- The members of the cover pull back to a flat cover of `Y'`.
  have hk (y : Y') : ∃ i, y ∈ Set.range (pullback.fst l (g i)) := by
    simpa only [Scheme.Pullback.range_fst, Set.mem_preimage] using hg (l y)
  rw [(Modules.jointlyFaithful_pullback_of_flat _ hk).jointlyReflectsIsomorphisms.isIso_iff]
  intro i
  -- On such a member the base change to `Y` factors through `Y₁ i`.
  have P := IsPullback.of_hasPullback f' (pullback.fst l (g i))
  have := (H i).isIso_higherDirectImageBaseChange_app q M
  rw [← K.toCommSq.isIso_higherDirectImageBaseChange_app_horiz_comp_iff_of_flat P]
  exact (h i).isIso_of_comp_eq (H i) (P.paste_horiz K) (pullback.snd l (g i))
    pullback.condition.symm

end JointlySurjective

variable (hg : Sieve.ofArrows Y₁ g ∈ Scheme.fpqcTopology Y)

include hg

/-- A higher direct image of a quasi-coherent module along a quasi-compact and quasi-separated
morphism is finite locally free if and only if it is so after base change to each member of a flat
fpqc covering family of the base. -/
theorem isFiniteLocallyFree_higherDirectImage_iff_of_fpqc :
    Modules.isFiniteLocallyFree Y ((f.higherDirectImage q).obj M) ↔
      ∀ i, Modules.isFiniteLocallyFree (Y₁ i)
        (((f₁ i).higherDirectImage q).obj ((Modules.pullback (g' i)).obj M)) := by
  have hiso (i : ι) := (H i).isIso_higherDirectImageBaseChange_app q M
  rw [Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology g hg]
  exact forall_congr' fun i ↦ (Modules.isFiniteLocallyFree (Y₁ i)).prop_iff_of_iso
    (asIso ((higherDirectImageBaseChange (H i).w q).app M))

/-- A higher direct image of a quasi-coherent module along a quasi-compact and quasi-separated
morphism is a vector bundle of rank `r` if and only if it is so after base change to each member of
a flat fpqc covering family of the base. -/
theorem isVectorBundleOfRank_higherDirectImage_iff_of_fpqc (r : ℕ) :
    Modules.isVectorBundleOfRank Y r ((f.higherDirectImage q).obj M) ↔
      ∀ i, Modules.isVectorBundleOfRank (Y₁ i) r
        (((f₁ i).higherDirectImage q).obj ((Modules.pullback (g' i)).obj M)) := by
  have hiso (i : ι) := (H i).isIso_higherDirectImageBaseChange_app q M
  rw [Modules.isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology g hg]
  exact forall_congr' fun i ↦ (Modules.isVectorBundleOfRank (Y₁ i) r).prop_iff_of_iso
    (asIso ((higherDirectImageBaseChange (H i).w q).app M))

end AlgebraicGeometry.Scheme.Hom
