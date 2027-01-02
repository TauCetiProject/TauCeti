/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Fiber.Dimension
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pullback
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Vanishing of higher direct images above the fibre dimension

Let `f : X ⟶ Y` be a proper morphism to a locally Noetherian scheme and `F` a quasi-coherent sheaf
on `X`. If the fibre of `f` over `y` has dimension below `q`, the stalk of `R^q f_* F` at `y` is
zero. Hence `R^q f_* F = 0` for every `q` above the dimensions of all the fibres. Neither `f` nor
`F` is assumed to be flat over `Y`.

By flat base change along `Spec 𝒪_{Y,y} ⟶ Y`, the statement at `y` is the vanishing of cohomology
above the dimension of the closed fibre over a Noetherian local ring, which is proved in
`TauCeti.AlgebraicGeometry.Cohomology.Proper.Fiber.Dimension`.

## Main results

In the namespace `AlgebraicGeometry.Scheme.Hom`:

* `subsingleton_stalk_higherDirectImage_of_topologicalKrullDim_fiber_lt`: the vanishing of
  the stalk at a point, in terms of the fibre over that point.
* `isZero_higherDirectImage_of_forall_topologicalKrullDim_fiber_lt`:
  the vanishing of `R^q f_* F` when all fibres have dimension below `q`.
* `isZero_higherDirectImage_of_relativeDimensionLE`: the same for a
  morphism of relative dimension at most `d` and `q > d`.

In the namespace `AlgebraicGeometry.Scheme.Modules`:

* `subsingleton_cohomology_of_forall_topologicalKrullDim_fiber_lt`:
  over a Noetherian ring, `H^q(X, F) = 0` when all fibres have dimension below `q`.

## References

* [The Stacks Project, Lemma 30.20.9 (02V7)](https://stacks.math.columbia.edu/tag/02V7), for
  coherent sheaves.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
  (F : X.Modules) [F.IsQuasicoherent] {q : ℕ}

/-- **Vanishing of the stalks of higher direct images above the fibre dimension.** Let `f` be a
proper morphism to a locally Noetherian scheme and `F` quasi-coherent. If the fibre of `f` over `y`
has dimension below `q`, then the stalk of `R^q f_* F` at `y` is zero. -/
@[stacks 02V7 "for quasi-coherent sheaves"]
theorem subsingleton_stalk_higherDirectImage_of_topologicalKrullDim_fiber_lt {y : Y}
    (hq : topologicalKrullDim (f.fiber y) < q) :
    Subsingleton (((f.higherDirectImage q).obj F).presheaf.stalk y) := by
  let g := Y.fromSpecStalk y
  let z := IsLocalRing.closedPoint (Y.presheaf.stalk y)
  have hz : g z = y := Y.fromSpecStalk_closedPoint
  have H : IsPullback (pullback.fst f g) (pullback.snd f g) f g := .of_hasPullback f g
  let : (pullback f g).Over (Spec (.of (Y.presheaf.stalk y))) := ⟨pullback.snd f g⟩
  have : IsProper (pullback f g ↘ Spec (.of (Y.presheaf.stalk y))) :=
    inferInstanceAs (IsProper (pullback.snd f g))
  -- The closed fibre of the base change has the dimension of the fibre of `f` over `y`.
  have hdim : topologicalKrullDim ((pullback.snd f g).fiber z) < q := by
    rwa [topologicalKrullDim_fiber_of_isPullback H z, hz]
  have :=
    Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt_of_isProper
      (Y.presheaf.stalk y) ((Scheme.Modules.pullback (pullback.fst f g)).obj F) hdim
  have h0 := (pullback.snd f g).isZero_higherDirectImage_of_subsingleton_cohomology
    ((Scheme.Modules.pullback (pullback.fst f g)).obj F) q
  have := H.isIso_higherDirectImageBaseChange_app q F
  have h1 : IsZero ((Scheme.Modules.pullback g).obj ((f.higherDirectImage q).obj F)) :=
    h0.of_iso (asIso ((higherDirectImageBaseChange H.w q).app F))
  have h2 := (Scheme.Modules.subsingleton_stalk_pullback_iff g _ (Flat.stalkMap g z)).mp
    ((Scheme.Modules.isZero_iff_forall_subsingleton_stalk _).mp h1 z)
  rwa [hz] at h2

/-- **Vanishing of higher direct images above the fibre dimension.** Let `f` be a proper morphism to
a locally Noetherian scheme. If every fibre of `f` has dimension below `q`, then `R^q f_* F = 0` for
every quasi-coherent sheaf `F`. -/
@[stacks 02V7 "for quasi-coherent sheaves"]
theorem isZero_higherDirectImage_of_forall_topologicalKrullDim_fiber_lt
    (hq : ∀ y, topologicalKrullDim (f.fiber y) < q) : IsZero ((f.higherDirectImage q).obj F) :=
  (Scheme.Modules.isZero_iff_forall_subsingleton_stalk _).mpr fun y ↦
    f.subsingleton_stalk_higherDirectImage_of_topologicalKrullDim_fiber_lt F (hq y)

/-- For a proper morphism `f` of relative dimension at most `d` to a locally Noetherian scheme,
`R^q f_* F = 0` for every quasi-coherent sheaf `F` and every `q > d`. -/
theorem isZero_higherDirectImage_of_relativeDimensionLE {d : ℕ} [RelativeDimensionLE d f]
    (hq : d < q) : IsZero ((f.higherDirectImage q).obj F) :=
  f.isZero_higherDirectImage_of_forall_topologicalKrullDim_fiber_lt F fun y ↦
    (RelativeDimensionLE.topologicalKrullDim_fiber_le (f := f) y).trans_lt (by exact_mod_cast hq)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `X` be proper over a Noetherian ring `R`. If every fibre of `X` over `Spec R` has dimension
below `q`, every quasi-coherent sheaf on `X` has vanishing cohomology in degree `q`. -/
theorem subsingleton_cohomology_of_forall_topologicalKrullDim_fiber_lt (R : Type u) [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ}
    (hq : ∀ s, topologicalKrullDim ((X ↘ Spec (.of R)).fiber s) < q) :
    Subsingleton (Cohomology F q) := by
  have h := (X ↘ Spec (.of R)).isZero_higherDirectImage_of_forall_topologicalKrullDim_fiber_lt F hq
  have := ModuleCat.subsingleton_of_isZero ((moduleSpecΓFunctor (R := .of R)).map_isZero h)
  exact (F.cohomologyHigherDirectImageSpecΓLinearEquiv R q).injective.subsingleton

end AlgebraicGeometry.Scheme.Modules
