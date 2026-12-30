/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.FiberVanishing
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Grauert
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-!
# Direct images of high-degree line bundles on relative curves

Let `f : X ⟶ S` be a smooth proper geometrically connected curve over a locally Noetherian
scheme. A line bundle of degree greater than `2g - 2` on each residue fibre, with `g` the genus
of that fibre, has vanishing positive higher direct images. Its ordinary pushforward is finite
locally free, commutes with arbitrary base change, and has rank `d + 1 - g` on a fibre of degree
`d`. The formation of every higher direct image commutes with arbitrary base change as well. When
this rank is constant, the pushforward gives a fixed-rank vector bundle. For base
changes of a fixed curve over a field, the rank and degree bound can use the original genus.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {S X : Scheme.{u}} {f : X ⟶ S} (L : InvertibleSheaf X)

local notation "L[" s "]" => Functor.obj (pullback (Scheme.Hom.fiberι f s)) L

section RelativeCurve

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- On a residue fibre, a line bundle of degree above `2g - 2` has vanishing first cohomology
and zeroth cohomology of dimension `d + 1 - g`, where `g` is the genus of that fibre. -/
theorem subsingleton_cohomology_one_and_fiberCohomologyFinrank_zero_of_two_mul_genus_sub_two_lt
    (s : S) (h : letI := f.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        L[s].eulerDegree (S.residueField s)) :
    letI := f.fiberOverSpecResidueField s
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) 1) ∧
      (fiberCohomologyFinrank L.obj f 0 s : ℤ) = L[s].eulerDegree (S.residueField s) + 1 -
        finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) := by
  let := f.fiberOverSpecResidueField s
  have : IsProper (f.fiber s ↘ Spec (S.residueField s)) :=
    f.isProper_fiberToSpecResidueField s
  have : SmoothOfRelativeDimension 1 (f.fiber s ↘ Spec (S.residueField s)) :=
    f.smoothOfRelativeDimension_fiberToSpecResidueField 1 s
  have : GeometricallyConnected (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (GeometricallyConnected (f.fiberToSpecResidueField s))
  let e := eqToIso (pullback_obj_obj (f.fiberι s) L)
  refine ⟨(subsingleton_cohomology_congr e 1).mp
    (L[s].subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree h), ?_⟩
  rw [fiberCohomologyFinrank_def, ← finrank_cohomology_congr (S.residueField s) e 0]
  exact L[s].finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth h

private theorem
    subsingletonCohomologyAtChartClosedPoints_of_forall_two_mul_genus_sub_two_lt_eulerDegree
    (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        L[s].eulerDegree (S.residueField s)) (U : S.affineOpens) :
    f.SubsingletonCohomologyAtChartClosedPoints L.obj U.property 1 := by
  refine (f.subsingletonCohomologyAtChartClosedPoints_iff L.obj U.property 1).2 fun x _ ↦ ?_
  have hx := h x.val
  exact (subsingleton_cohomology_one_and_fiberCohomologyFinrank_zero_of_two_mul_genus_sub_two_lt
    (f := f) L x.val hx).1

/-- On a residue fibre where the line bundle has degree greater than `2g - 2`, with `g` the
genus of that fibre, every positive-degree cohomology vanishes: in degree one by Riemann–Roch, and
above because the fibre is a curve. The base need not be locally Noetherian. -/
theorem subsingleton_cohomology_fiber_of_two_mul_genus_sub_two_lt
    (s : S) (h : letI := f.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        L[s].eulerDegree (S.residueField s))
    (n : ℕ) (hn : 0 < n) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) n) := by
  by_cases h₁ : n = 1
  · subst n
    exact (subsingleton_cohomology_one_and_fiberCohomologyFinrank_zero_of_two_mul_genus_sub_two_lt
      (f := f) L s h).1
  · let := f.fiberOverSpecResidueField s
    have : IsProper (f.fiber s ↘ Spec (S.residueField s)) :=
      f.isProper_fiberToSpecResidueField s
    have : SmoothOfRelativeDimension 1 (f.fiber s ↘ Spec (S.residueField s)) :=
      f.smoothOfRelativeDimension_fiberToSpecResidueField 1 s
    let e := eqToIso (pullback_obj_obj (f.fiberι s) L)
    exact (subsingleton_cohomology_congr e n).mp
      (subsingleton_cohomology_of_two_le_of_smooth (S.residueField s) L[s].obj n (by omega))

variable [IsLocallyNoetherian S]

/-- Every positive higher direct image vanishes when the degree of the line bundle is greater
than `2g - 2` on each residue fibre of the relative curve. -/
theorem isZero_higherDirectImage_of_forall_two_mul_genus_sub_two_lt_eulerDegree
    (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        L[s].eulerDegree (S.residueField s))
    (n : ℕ) (hn : 0 < n) : IsZero ((f.higherDirectImage n).obj L.obj) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  exact f.isZero_higherDirectImage_of_forall_subsingleton_cohomology_fiber L.obj
    (fun x ↦ L.obj.flat_stalk_over_target f x) n
    (fun s ↦ L.subsingleton_cohomology_fiber_of_two_mul_genus_sub_two_lt s (h s) n hn)

/-- The ordinary direct image of a fibrewise high-degree line bundle is finite locally free.
The base need not be reduced. -/
def highDegreePushforward (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
    2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
      L[s].eulerDegree (S.residueField s)) : FiniteLocallyFreeSheaf S := by
  have := SmoothOfRelativeDimension.smooth 1 f
  refine ⟨(pushforward f).obj L.obj,
    f.isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber L.obj
      (fun x ↦ L.obj.flat_stalk_over_target f x) (fun s ↦ ?_)⟩
  have hd := h s
  exact (subsingleton_cohomology_one_and_fiberCohomologyFinrank_zero_of_two_mul_genus_sub_two_lt
    (f := f) L s hd).1

/-- The section bundle has the ordinary pushforward as its underlying sheaf. -/
@[simp]
theorem highDegreePushforward_obj (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
    2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
      L[s].eulerDegree (S.residueField s)) :
    (L.highDegreePushforward (f := f) h).obj = (pushforward f).obj L.obj :=
  (rfl)

/-- The rank at a point is the degree on its residue fibre plus one minus that fibre's genus. -/
theorem rank_highDegreePushforward (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
    2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
      L[s].eulerDegree (S.residueField s)) (s : S) :
    letI := f.fiberOverSpecResidueField s
    ((L.highDegreePushforward (f := f) h).rank s : ℤ) = L[s].eulerDegree (S.residueField s) + 1 -
      finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) := by
  let := f.fiberOverSpecResidueField s
  have := SmoothOfRelativeDimension.smooth 1 f
  have hr :=
    f.rank_pushforward_eq_fiberCohomologyFinrank_of_subsingletonCohomologyAtChartClosedPoints
      L.obj (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (iSup_affineOpens_eq_top S)
      (fun x ↦ L.obj.flat_stalk_over_target f x)
      (L.subsingletonCohomologyAtChartClosedPoints_of_forall_two_mul_genus_sub_two_lt_eulerDegree
        (f := f) h)
      s
  have hd := h s
  have hh :=
    subsingleton_cohomology_one_and_fiberCohomologyFinrank_zero_of_two_mul_genus_sub_two_lt
      (f := f) L s hd
  exact (congrArg (fun n : ℕ ↦ (n : ℤ)) hr).trans hh.2

/-- The canonical direct-image base-change map is an isomorphism. The receiving base need
not be locally Noetherian and the base map need not be flat. -/
theorem isIso_pushforwardBaseChange_app_of_forall_two_mul_genus_sub_two_lt_eulerDegree
    (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        L[s].eulerDegree (S.residueField s))
    {T Y : Scheme.{u}} {g : T ⟶ S} {q : Y ⟶ X} {f' : Y ⟶ T}
    (G : IsPullback q f' f g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange G.toCommSq).app L.obj) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  exact f.isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints L.obj
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property)
    (fun _ x _ ↦ L.obj.flat_stalk_over_target f x)
    (L.subsingletonCohomologyAtChartClosedPoints_of_forall_two_mul_genus_sub_two_lt_eulerDegree
      (f := f) h) (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) G

/-- **Cohomology and base change in every degree.** If the degree of the line bundle is greater
than `2g - 2` on each residue fibre of the relative curve, the formation of every higher direct
image `Rⁿ f_* L` commutes with every base change: for every cartesian square over `f` the base
change map `g^* Rⁿ f_* L ⟶ Rⁿ f'_* g'^* L` is an isomorphism. The receiving base need not be
locally Noetherian and the base map need not be flat. -/
theorem higherDirectImageCommutesWithBaseChange_of_forall_two_mul_genus_sub_two_lt_eulerDegree
    (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
        L[s].eulerDegree (S.residueField s))
    (n : ℕ) : f.HigherDirectImageCommutesWithBaseChange L.obj n := by
  have := SmoothOfRelativeDimension.smooth 1 f
  -- The base change map in degree `n` is bijective, as `Hⁿ⁺¹` vanishes on the fibres.
  exact (f.higherDirectImageCommutesWithBaseChange_iff _ n).2 fun _ _ _ _ g G ↦
    f.isIso_higherDirectImageBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints_succ L.obj
      (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property)
      (fun _ x _ ↦ L.obj.flat_stalk_over_target f x) n
      (fun _ _ _ ↦ L.subsingleton_cohomology_fiber_of_two_mul_genus_sub_two_lt _ (h _) (n + 1)
        n.succ_pos)
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) G

/-- If the degree plus one minus the genus is `r` on each fibre, the section bundle has fixed
rank `r`. -/
def highDegreePushforwardFixedRank (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
    2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
      L[s].eulerDegree (S.residueField s)) (r : ℕ)
    (hr : ∀ s : S, letI := f.fiberOverSpecResidueField s
      L[s].eulerDegree (S.residueField s) + 1 -
        finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) = (r : ℤ)) :
    FiniteLocallyFreeSheaf.FixedRank S r := by
  refine ⟨L.highDegreePushforward (f := f) h, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 ?_⟩
  intro s
  exact_mod_cast (L.rank_highDegreePushforward (f := f) h s).trans (hr s)

/-- The fixed-rank section bundle has the ordinary pushforward as its underlying sheaf. -/
@[simp]
theorem highDegreePushforwardFixedRank_obj_obj (h : ∀ s : S, letI := f.fiberOverSpecResidueField s
    2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
      L[s].eulerDegree (S.residueField s)) (r : ℕ)
    (hr : ∀ s : S, letI := f.fiberOverSpecResidueField s
      L[s].eulerDegree (S.residueField s) + 1 -
        finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) = (r : ℤ)) :
    (L.highDegreePushforwardFixedRank (f := f) h r hr).obj.obj = (pushforward f).obj L.obj :=
  (rfl)

end RelativeCurve

section FixedCurve

variable {k : Type u} [Field k] {C : Scheme.{u}}
  [C.Over (Spec (.of k))] [S.Over (Spec (.of k))] {p : X ⟶ C}

variable
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]

private theorem two_mul_fiber_genus_sub_two_lt_eulerDegree_of_isPullback
    (H : IsPullback p f (C ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    (hL : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (C.genus k : ℤ) - 2 < L[s].eulerDegree (S.residueField s)) (s : S) :
    letI := f.fiberOverSpecResidueField s
    2 * (finrank (S.residueField s) (Cohomology (trivial (f.fiber s)).obj 1) : ℤ) - 2 <
      L[s].eulerDegree (S.residueField s) := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  simpa only [H.finrank_cohomology_trivial_fiber_one_eq_genus s] using hL s

variable [IsLocallyNoetherian S]

/-- On the base change of a smooth proper geometrically connected curve of genus `g`, a line
bundle of degree greater than `2g - 2` on every residue fibre has vanishing positive higher
direct images. -/
theorem isZero_higherDirectImage_of_two_mul_genus_sub_two_lt_eulerDegree_of_isPullback
    (H : IsPullback p f (C ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    (hL : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (C.genus k : ℤ) - 2 < L[s].eulerDegree (S.residueField s))
    (n : ℕ) (hn : 0 < n) : IsZero ((f.higherDirectImage n).obj L.obj) := by
  have : IsProper f := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback H inferInstance
  exact L.isZero_higherDirectImage_of_forall_two_mul_genus_sub_two_lt_eulerDegree
    (L.two_mul_fiber_genus_sub_two_lt_eulerDegree_of_isPullback H hL) n hn

/-- On the base change of a smooth proper geometrically connected curve of genus `g`, the
canonical pushforward comparison for a line bundle of degree greater than `2g - 2` on every
residue fibre is an isomorphism for any further base change. -/
theorem isIso_pushforwardBaseChange_app_of_two_mul_genus_sub_two_lt_eulerDegree_of_isPullback
    (H : IsPullback p f (C ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    (hL : ∀ s : S, letI := f.fiberOverSpecResidueField s
      2 * (C.genus k : ℤ) - 2 < L[s].eulerDegree (S.residueField s))
    {T Y : Scheme.{u}} {g : T ⟶ S} {q : Y ⟶ X} {f' : Y ⟶ T}
    (G : IsPullback q f' f g) :
    IsIso ((Scheme.Modules.pushforwardBaseChange G.toCommSq).app L.obj) := by
  have : IsProper f := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback H inferInstance
  exact L.isIso_pushforwardBaseChange_app_of_forall_two_mul_genus_sub_two_lt_eulerDegree
    (L.two_mul_fiber_genus_sub_two_lt_eulerDegree_of_isPullback H hL) G

/-- On a base change of a fixed smooth proper geometrically connected curve, a line bundle
of constant fibre degree `d > 2g - 2` has a section bundle of rank `d + 1 - g`, where `g` is
the genus of the original curve. -/
def highDegreePushforwardFixedRankOfIsPullback
    (H : IsPullback p f (C ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    (r : ℕ) (d : ℤ) (hd : 2 * (C.genus k : ℤ) - 2 < d)
    (hL : ∀ s : S, letI := f.fiberOverSpecResidueField s
      L[s].eulerDegree (S.residueField s) = d) (hr : d + 1 - C.genus k = (r : ℤ)) :
    FiniteLocallyFreeSheaf.FixedRank S r := by
  have : IsProper f := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback H inferInstance
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  exact L.highDegreePushforwardFixedRank (f := f)
    (L.two_mul_fiber_genus_sub_two_lt_eulerDegree_of_isPullback H
      (fun s ↦ by simpa only [hL s] using hd)) r
    (fun s ↦ by simpa only [H.finrank_cohomology_trivial_fiber_one_eq_genus s, hL s] using hr)

/-- For the fixed-curve specialization, the underlying sheaf is the ordinary pushforward. -/
@[simp]
theorem highDegreePushforwardFixedRankOfIsPullback_obj_obj
    (H : IsPullback p f (C ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    (r : ℕ) (d : ℤ) (hd : 2 * (C.genus k : ℤ) - 2 < d)
    (hL : ∀ s : S, letI := f.fiberOverSpecResidueField s
      L[s].eulerDegree (S.residueField s) = d) (hr : d + 1 - C.genus k = (r : ℤ)) :
    (L.highDegreePushforwardFixedRankOfIsPullback H r d hd hL hr).obj.obj =
      (pushforward f).obj L.obj :=
  (rfl)

end FixedCurve

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
