/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.AlgebraicGeometry.AbelianVariety.AmpleCohomology
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-!
# Direct images of relatively ample line bundles on abelian schemes

Let `π : A ⟶ S` be an abelian scheme and `L` a relatively ample line bundle on `A`. On every fibre
`A_s` the restriction `L_s` is ample, so `H^q(A_s, L_s) = 0` for `q > 0` and `H^0(A_s, L_s) ≠ 0`, by
the corresponding results for abelian varieties. If `S` is locally Noetherian, possibly nonreduced,
cohomology and base change then give:

* `R^q π_* L = 0` for `q > 0`;
* `π_* L` is finite locally free, and its rank at `s` is `dim_{κ(s)} H^0(A_s, L_s)`, which is
  positive;
* the formation of `R^q π_* L` commutes with every base change `S' ⟶ S`, for every `q`.

## Main results

All the names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `subsingleton_cohomology_fiber_of_isAmple_pullback_fiberι` and
  `fiberCohomologyFinrank_zero_pos_of_isAmple_pullback_fiberι`: the cohomology of a fibre on which
  the line bundle is ample.
* `isZero_higherDirectImage_of_isRelativelyAmple`: the higher direct images vanish.
* `isFiniteLocallyFree_pushforward_of_isRelativelyAmple` and
  `rank_pushforward_eq_fiberCohomologyFinrank_of_isRelativelyAmple`: the direct image is finite
  locally free, of rank the dimension of the space of sections on the fibre, which is positive
  (`rank_pushforward_pos_of_isRelativelyAmple`).
* `higherDirectImageCommutesWithBaseChange_of_isRelativelyAmple`: base change in every degree.

## References

* D. Mumford, *Abelian Varieties*, §5 and §16.
* D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, Chapter 6, §2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S) {L : InvertibleSheaf A.toScheme}

/-- **A line bundle on an abelian scheme which is ample on the fibre at `s` has no higher cohomology
on that fibre**: `H^q(A_s, L_s) = 0` for `q > 0`. -/
theorem subsingleton_cohomology_fiber_of_isAmple_pullback_fiberι {s : S}
    (hL : (LineBundleClass.pullback (A.toOver.hom.fiberι s) (LineBundleClass.mk L)).IsAmple)
    {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (A.toOver.hom.fiberι s)).obj L.obj) q) := by
  rw [← InvertibleSheaf.pullback_obj_obj]
  -- The base change of `A` to `Spec κ(s)` is an abelian variety, whose underlying scheme is by
  -- definition the fibre `A_s`: both are the fibre product of `A` and `Spec κ(s)`.
  let B := (A.baseChange (S.fromSpecResidueField s)).toAbelianVariety
  exact B.subsingleton_cohomology_of_isAmple (LineBundleClass.pullback_mk _ L ▸ hL) hq

/-- **A line bundle on an abelian scheme which is ample on the fibre at `s` has nonzero sections on
that fibre**: `dim_{κ(s)} H^0(A_s, L_s) > 0`. -/
theorem fiberCohomologyFinrank_zero_pos_of_isAmple_pullback_fiberι {s : S}
    (hL : (LineBundleClass.pullback (A.toOver.hom.fiberι s) (LineBundleClass.mk L)).IsAmple) :
    0 < fiberCohomologyFinrank L.obj A.toOver.hom 0 s := by
  rw [Nat.pos_iff_ne_zero, Ne, A.toOver.hom.fiberCohomologyFinrank_eq_zero_iff L.obj 0 s,
    not_subsingleton_iff_nontrivial, ← InvertibleSheaf.pullback_obj_obj]
  -- As above, the abelian variety is the fibre `A_s` by definition.
  let B := (A.baseChange (S.fromSpecResidueField s)).toAbelianVariety
  exact B.nontrivial_cohomology_zero_of_isAmple (LineBundleClass.pullback_mk _ L ▸ hL)

variable [IsLocallyNoetherian S]

/-- **The higher direct images of a relatively ample line bundle on an abelian scheme vanish**:
`R^q π_* L = 0` for `q > 0`, over a locally Noetherian base. -/
theorem isZero_higherDirectImage_of_isRelativelyAmple
    (hL : (LineBundleClass.mk L).IsRelativelyAmple A.toOver.hom) {q : ℕ} (hq : 0 < q) :
    IsZero ((A.toOver.hom.higherDirectImage q).obj L.obj) :=
  A.toOver.hom.isZero_higherDirectImage_of_forall_subsingleton_cohomology_fiber L.obj
    (fun x ↦ L.obj.flat_stalk_over_target _ x) q
    fun s ↦ A.subsingleton_cohomology_fiber_of_isAmple_pullback_fiberι
      (hL.isAmple_pullback_fiberι s) hq

/-- **The direct image of a relatively ample line bundle on an abelian scheme is finite locally
free**, over a locally Noetherian base. -/
theorem isFiniteLocallyFree_pushforward_of_isRelativelyAmple
    (hL : (LineBundleClass.mk L).IsRelativelyAmple A.toOver.hom) :
    isFiniteLocallyFree S ((Scheme.Modules.pushforward A.toOver.hom).obj L.obj) :=
  A.toOver.hom.isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber L.obj
    (fun x ↦ L.obj.flat_stalk_over_target _ x)
    fun s ↦ A.subsingleton_cohomology_fiber_of_isAmple_pullback_fiberι
      (hL.isAmple_pullback_fiberι s) one_pos

/-- The rank at `s` of the direct image of a relatively ample line bundle `L` on an abelian scheme
is `dim_{κ(s)} H^0(A_s, L_s)`. -/
theorem rank_pushforward_eq_fiberCohomologyFinrank_of_isRelativelyAmple
    (hL : (LineBundleClass.mk L).IsRelativelyAmple A.toOver.hom) (s : S) :
    FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pushforward A.toOver.hom).obj L.obj,
      A.isFiniteLocallyFree_pushforward_of_isRelativelyAmple hL⟩ s =
        fiberCohomologyFinrank L.obj A.toOver.hom 0 s :=
  let π := A.toOver.hom
  π.rank_pushforward_eq_fiberCohomologyFinrank_of_forall_subsingleton_cohomology_one_fiber
    L.obj (fun x ↦ L.obj.flat_stalk_over_target _ x) (fun s ↦
      A.subsingleton_cohomology_fiber_of_isAmple_pullback_fiberι (hL.isAmple_pullback_fiberι s)
        one_pos) s

/-- The direct image of a relatively ample line bundle on an abelian scheme has positive rank at
every point of the base. -/
theorem rank_pushforward_pos_of_isRelativelyAmple
    (hL : (LineBundleClass.mk L).IsRelativelyAmple A.toOver.hom) (s : S) :
    0 < FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pushforward A.toOver.hom).obj L.obj,
      A.isFiniteLocallyFree_pushforward_of_isRelativelyAmple hL⟩ s := by
  rw [rank_pushforward_eq_fiberCohomologyFinrank_of_isRelativelyAmple A hL s]
  exact A.fiberCohomologyFinrank_zero_pos_of_isAmple_pullback_fiberι (hL.isAmple_pullback_fiberι s)

/-- **The direct images of a relatively ample line bundle on an abelian scheme commute with base
change.** Over a locally Noetherian base `S`, the formation of `R^q π_* L` commutes with every base
change `S' ⟶ S`, for every `q`. For `q = 0` this is the statement for `π_* L`, by
`AlgebraicGeometry.Scheme.Hom.higherDirectImageCommutesWithBaseChange_zero_iff`. -/
theorem higherDirectImageCommutesWithBaseChange_of_isRelativelyAmple
    (hL : (LineBundleClass.mk L).IsRelativelyAmple A.toOver.hom) (q : ℕ) :
    A.toOver.hom.HigherDirectImageCommutesWithBaseChange L.obj q :=
  A.toOver.hom.higherDirectImageCommutesWithBaseChange_of_forall_subsingleton_cohomology_succ_fiber
    L.obj (fun x ↦ L.obj.flat_stalk_over_target _ x) q fun s ↦
      A.subsingleton_cohomology_fiber_of_isAmple_pullback_fiberι (hL.isAmple_pullback_fiberι s)
        q.succ_pos

end TauCeti.AlgebraicGeometry.AbelianScheme
