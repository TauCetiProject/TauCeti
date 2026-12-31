/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveLineFibration.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.FlatHigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.HigherDirectImage.Basic
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.ProjectiveLineFibration.FiberDegree
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Direct images along a fibration by projective lines

Let `p : X ⟶ Y` be a fibration by projective lines and `L` a line bundle of fiber degree `d`. This
file computes the direct images of `L`.

* `p_* L` is locally free of rank `d + 1` if `d ≥ 0`, or zero if `d < 0`.
* `R¹p_* L` is locally free of rank `-d - 1` if `d ≤ -2`, or zero if `-1 ≤ d`.
* `R^q p_* F = 0` for `q ≥ 2` and every quasi-coherent module `F`.
* The formation of `R^q p_* L` commutes with every base change `Y' ⟶ Y`, for all `q`.

No hypothesis on `Y` is needed. The ranks and the vanishing hold over the charts, where `p` is the
projective line over a ring, and descend along the flat cover. Smoothness of `p` and invertibility
of `L` give flatness of `L` over `Y`. Since the higher direct images of `L` are finite locally free,
the flat higher cohomology criterion gives base change over `Y` itself.

## References

* Stacks Project, [Tag 01XW](https://stacks.math.columbia.edu/tag/01XW) for projective space
  and [Tag 01XX](https://stacks.math.columbia.edu/tag/01XX) for the projective bundle formula
  with base change.
* M. Demazure, *Une démonstration algébrique d'un théorème de Bott*, Invent. Math. 5 (1968),
  no. 2, Proposition, part 1, for the ranks on locally trivial forms over a `ℚ`-scheme.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-- On a fibration by projective lines the higher direct images of a quasi-coherent module vanish
in degrees at least two. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_of_isProjectiveLineFibration
    (p : X ⟶ Y)
    [IsProjectiveLineFibration p] (F : X.Modules)
    [F.IsQuasicoherent] {q : ℕ} (hq : 2 ≤ q) : IsZero ((p.higherDirectImage q).obj F) := by
  obtain ⟨ι, c, hc⟩ := IsProjectiveLineFibration.exists_charts (p := p)
  -- The two descent arguments adapt the proofs of
  -- `Scheme.Hom.isZero_higherDirectImage_iff_of_flat_of_jointlySurjective` and
  -- `Scheme.Hom.isVectorBundleOfRank_higherDirectImage_iff_of_fpqc` (#70803).
  -- Applying flat base change one chart at a time avoids costly kernel reductions of
  -- projective space when specializing the family lemmas.
  have hg := Scheme.jointlySurjective_of_mem_fpqcTopology hc
  rw [(jointlyFaithful_pullback_of_flat _ hg).jointlyReflectsIsomorphisms.isZero_iff]
  intro i
  have := (c i).isPullback.isIso_higherDirectImageBaseChange_app q F
  refine (asIso ((higherDirectImageBaseChange (c i).isPullback.w q).app F)).isZero_iff.2 ?_
  let b := Pi.basisFun (c i).R (Fin 2)
  exact Scheme.Hom.isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
    (R := (c i).R) (M := Fin 2 → (c i).R) (𝟙 (projectiveLine (c i).R))
    (projectiveLine (c i).R ↘ Spec (.of (c i).R)) b b.span_eq
    ((Scheme.Modules.pullback (c i).total).obj F) q
    (by simpa only [Fintype.card_fin] using hq)

namespace HasFiberDegree

variable {L : X.Modules} [L.IsQuasicoherent] {d : ℤ}

/-- **The direct images of a line bundle of fiber degree `d` along a fibration by projective lines
are locally free**, of the same rank as the cohomology of `𝒪(d)` on a projective line: `d + 1` in
degree `0` and `-d - 1` in degree `1`, where a negative number stands for zero, and zero in all
other degrees. -/
theorem isVectorBundleOfRank_higherDirectImage (hL : HasFiberDegree p L d) (q : ℕ) :
    isVectorBundleOfRank Y (projectiveLine.twistingSheafCohomologyRankFormula d q)
      ((p.higherDirectImage q).obj L) := by
  have := hL.isProjectiveLineFibration
  obtain ⟨ι, c, hc, hcL⟩ := hasFiberDegree_iff.1 hL
  rw [isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology _ hc]
  intro i
  have := (c i).isPullback.isIso_higherDirectImageBaseChange_app q L
  refine ((isVectorBundleOfRank _ _).prop_iff_of_iso
    (asIso ((higherDirectImageBaseChange (c i).isPullback.w q).app L))).2 ?_
  obtain ⟨e⟩ := projectiveLine.nonempty_iso_higherDirectImage_twistingSheaf_free (c i).R d q
  refine (isVectorBundleOfRank _ _).prop_of_iso
    (e.symm ≪≫ (Scheme.Hom.higherDirectImage
      (projectiveLine (c i).R ↘ Spec (.of (c i).R)) q).mapIso (hcL i).some.symm)
    ?_
  simpa only [FiniteLocallyFreeSheaf.FixedRank.free_obj] using
    (FiniteLocallyFreeSheaf.FixedRank.free (Spec (.of (c i).R))
      (projectiveLine.twistingSheafCohomologyRankFormula d q)).isVectorBundleOfRank_obj_obj

/-- **The direct image of a line bundle of fiber degree `d` along a fibration by projective lines is
locally free of rank `d + 1` if `d ≥ 0`**, and of rank zero if `d < 0`. -/
theorem isVectorBundleOfRank_pushforward (hL : HasFiberDegree p L d) :
    isVectorBundleOfRank Y (d + 1).toNat ((pushforward p).obj L) :=
  (isVectorBundleOfRank Y _).prop_of_iso (p.higherDirectImageZeroIso.app L)
    (projectiveLine.twistingSheafCohomologyRankFormula_zero d ▸
      hL.isVectorBundleOfRank_higherDirectImage 0)

/-- The first direct image of a line bundle of fiber degree `d` on a fibration by projective lines
is locally free of rank `-d - 1` if `d ≤ -2`, and of rank zero if `-1 ≤ d`. -/
theorem isVectorBundleOfRank_higherDirectImage_one (hL : HasFiberDegree p L d) :
    isVectorBundleOfRank Y (-d - 1).toNat ((p.higherDirectImage 1).obj L) :=
  projectiveLine.twistingSheafCohomologyRankFormula_one d ▸
    hL.isVectorBundleOfRank_higherDirectImage 1

/-- **The direct images of a line bundle of fiber degree `d` along a fibration by projective
lines commute with every base change.** -/
theorem higherDirectImageCommutesWithBaseChange (hL : HasFiberDegree p L d) (q : ℕ) :
    p.HigherDirectImageCommutesWithBaseChange L q :=
  have := hL.isProjectiveLineFibration
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have := hL.isInvertible
  .of_isFiniteLocallyFree (Scheme.Modules.IsFlatOver.of_flat p) fun j _ ↦
    Y.isVectorBundleOfRank_le_isFiniteLocallyFree _ _ (hL.isVectorBundleOfRank_higherDirectImage j)

/-- The direct image of a line bundle of fiber degree `d` along a fibration by projective lines
commutes with every base change. -/
theorem isIso_pushforwardBaseChange_app (hL : HasFiberDegree p L d) {X' Y' : Scheme.{u}}
    {p' : X' ⟶ Y'} {a : X' ⟶ X} {g : Y' ⟶ Y} (H : IsPullback a p' p g) :
    IsIso ((pushforwardBaseChange H.toCommSq).app L) :=
  (p.higherDirectImageCommutesWithBaseChange_zero_iff L).1
    (hL.higherDirectImageCommutesWithBaseChange 0) H

/-- The direct image of a line bundle of negative fiber degree is zero. -/
theorem isZero_pushforward (hL : HasFiberDegree p L d) (hd : d < 0) :
    IsZero ((pushforward p).obj L) := by
  simpa only [Int.toNat_of_nonpos (show d + 1 ≤ 0 by omega), isVectorBundleOfRank_zero_iff] using
    hL.isVectorBundleOfRank_pushforward

/-- The higher direct images of a line bundle of fiber degree at least `-1` are zero. -/
theorem isZero_higherDirectImage (hL : HasFiberDegree p L d) (hd : -1 ≤ d) {q : ℕ} (hq : 0 < q) :
    IsZero ((p.higherDirectImage q).obj L) := by
  obtain rfl | hq : q = 1 ∨ 2 ≤ q := by omega
  · simpa only [Int.toNat_of_nonpos (show -d - 1 ≤ 0 by omega), isVectorBundleOfRank_zero_iff]
      using hL.isVectorBundleOfRank_higherDirectImage_one
  · have := hL.isProjectiveLineFibration
    exact p.isZero_higherDirectImage_of_isProjectiveLineFibration L hq

/-- All direct images of a line bundle of fiber degree `-1` are zero. -/
theorem isZero_higherDirectImage_of_degree_neg_one (hL : HasFiberDegree p L (-1)) (q : ℕ) :
    IsZero ((p.higherDirectImage q).obj L) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · exact (hL.isZero_pushforward (by omega)).of_iso (p.higherDirectImageZeroIso.app L)
  · exact hL.isZero_higherDirectImage le_rfl hq

end HasFiberDegree

end TauCeti.AlgebraicGeometry
