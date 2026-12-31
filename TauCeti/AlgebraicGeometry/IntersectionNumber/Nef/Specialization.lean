/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.LocallyConstant
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Closure
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.BaseChange
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Component
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.ValuativeCriterion.Specialization

/-!
# Nefness and numerical triviality under specialization

Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `a` a line-bundle class on
`X`. If a point `s` of `S` specializes to `t` and `a` is nef on the fibre `X_t`, then `a` is nef on
the fibre `X_s`. As every point of `S` specializes to a closed point, relative nefness of `a`, which
is tested on all fibres of `f`, can be tested on the fibres over the closed points of `S`. A class
is numerically trivial exactly when it and its inverse are nef, so the same holds for numerical
triviality. The degrees are taken over the residue fields of the points of `S`, and no hypothesis is
made on these fields or on the fibres of `f`.

## Method

For `s ≠ t`, the local ring of `closure {s}` at `t`, a Noetherian subring of `κ(s)`, is dominated by
a discrete valuation ring `V` of `κ(s)`. After base change to `V`, let `C` be an integral curve in
the generic fibre. Its scheme-theoretic closure `M` in `X_V` is proper and flat over `V`, of
relative dimension at most one, so `a` has the same degree on `C` and on the special fibre of `M`.
The latter is a closed subscheme of the special fibre of `X_V`, of dimension at most one but
possibly reducible and nonreduced. By the component formula, a nef class has nonnegative degree on
it.

The converse implication fails: a class that is numerically trivial on the generic fibre of a family
of curves can have nonzero degrees, of sum zero, on the components of a special fibre.

## Main results

* `LineBundleClass.IsNef.eulerDegree_nonneg`: a nef class on a proper scheme of dimension at most
  one over a field has nonnegative degree;
* `LineBundleClass.isNef_genericFiber_of_isNef_specialFiber`: over a discrete valuation ring, a
  class nef on the special fibre is nef on the generic fibre;
* `LineBundleClass.isNef_fiber_of_specializes` and
  `LineBundleClass.numericallyTrivial_fiber_of_specializes`: nefness and numerical triviality on a
  fibre pass to the fibres over the generizations of the point;
* `LineBundleClass.isRelNef_iff_forall_isClosed` and
  `LineBundleClass.relNumericallyTrivial_iff_forall_isClosed`: relative nefness and relative
  numerical triviality can be tested over the closed points of the base.

## References

* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), Remark 2.22.
* [The Stacks Project, Lemma 00PH](https://stacks.math.columbia.edu/tag/00PH): discrete valuation
  rings dominating a Noetherian local domain.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- **A nef class has nonnegative degree on a scheme of dimension at most one.** The scheme is
proper over the field `k`; it may be reducible or nonreduced. The degree is the sum of the degrees
on the one-dimensional components, weighted by the lengths of the local rings at their generic
points. -/
theorem IsNef.eulerDegree_nonneg {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) {a : LineBundleClass X}
    (ha : IsNef k (X ↘ Spec (.of k)) a) : 0 ≤ eulerDegree k a := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hcomp := eulerIntersectionNumber_eq_finsum_genericPoints k (ι := Unit) (by simpa using hX)
    fun _ ↦ a
  rw [eulerIntersectionNumber_eq_eulerDegree k hX] at hcomp
  rw [hcomp]
  refine finsum_nonneg fun ξ ↦ finsum_nonneg fun hξ ↦ mul_nonneg (Int.natCast_nonneg _) ?_
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩
  have hdim : topologicalKrullDim I.subscheme = 1 := by
    rw [I.topologicalKrullDim_subscheme, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    simpa using hξ.2
  have : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [← comp_over I.subschemeι (Spec (.of k))]
    infer_instance
  have : CompactSpace I.subscheme := I.subschemeι.isClosedEmbedding.compactSpace
  have : QuasiSeparatedSpace I.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (I.subscheme ↘ Spec (.of k))
  change 0 ≤ eulerIntersectionNumber k fun _ : Unit ↦ LineBundleClass.pullback I.subschemeι a
  rw [eulerIntersectionNumber_eq_eulerDegree k hdim.le, ← intersectionNumber_def]
  exact ha.intersectionNumber_nonneg I.subschemeι (comp_over I.subschemeι (Spec (.of k))).symm hdim

/-- **Nefness spreads from the special fibre to the generic fibre.** Let `X` be a proper scheme over
a discrete valuation ring `R` with fraction field `K`. A line-bundle class on `X` that is nef on the
special fibre is nef on the generic fibre. -/
theorem isNef_genericFiber_of_isNef_specialFiber {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} [IsProper f] {a : LineBundleClass X}
    (ha : IsNef (ResidueField R) (specialFiber R f).hom (pullback (specialFiberι R f) a)) :
    IsNef K (genericFiber R K f).hom (pullback (genericFiberι R K f) a) := by
  refine (isNef_iff _ _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_
  have : RelativeDimensionLE 1 (C ↘ Spec (.of K)) := (relativeDimensionLE_iff_of_field _).2 hC.le
  -- Close up the curve `C` to a flat proper family of curves `M` over `R`.
  let M := Model.closure i hi.symm
  let j : M.total ⟶ X := Model.closureι i hi.symm
  have hj : j ≫ f = M.toBase := Model.closureι_toBase i hi.symm
  have : IsProper M.toBase := Model.isProper_closure i hi.symm
  have := M.flat
  let : M.total.Over (Spec (.of R)) := ⟨M.toBase⟩
  have : IsProper (M.total ↘ Spec (.of R)) := ‹IsProper M.toBase›
  have : Flat (M.total ↘ Spec (.of R)) := ‹Flat M.toBase›
  have : RelativeDimensionLE 1 (M.total ↘ Spec (.of R)) :=
    inferInstanceAs (RelativeDimensionLE 1 M.toBase)
  -- The special fibre of `M` is closed in that of `X`.
  let M₀ := (specialFiber R M.toBase).left
  let : M₀.Over (Spec (.of (ResidueField R))) := ⟨(specialFiber R M.toBase).hom⟩
  let j₀ : M₀ ⟶ (specialFiber R f).left := (isPullback_specialFiber R f).lift
    (specialFiberι R M.toBase ≫ j) (specialFiber R M.toBase).hom (by
      rw [Category.assoc, hj, specialFiberι_toBase])
  have hj₀ : j₀ ≫ specialFiberι R f = specialFiberι R M.toBase ≫ j := IsPullback.lift_fst _ _ _ _
  have hj₀' : j₀ ≫ (specialFiber R f).hom = M₀ ↘ Spec (.of (ResidueField R)) :=
    IsPullback.lift_snd _ _ _ _
  have := isClosedImmersion_specialFiberι R f
  have := isClosedImmersion_specialFiberι R M.toBase
  have : IsClosedImmersion (j₀ ≫ specialFiberι R f) := hj₀ ▸ inferInstance
  have : IsClosedImmersion j₀ := .of_comp_isClosedImmersion _ (specialFiberι R f)
  -- Degrees are constant in the family `M`, and nonnegative on its special fibre.
  have hdeg := (pullback j a).eulerDegree_pullback_eq_of_isPullback
    (R := R) (K' := ResidueField R) (Y := C) (Y' := M₀) M.isPullback_genericι
    (isPullback_specialFiber R M.toBase)
  rw [intersectionNumber_def, pullback_comp, ← Model.genericι_closureι i hi.symm, ← pullback_comp,
    hdeg, pullback_comp, ← hj₀, ← pullback_comp]
  have : IsProper (M₀ ↘ Spec (.of (ResidueField R))) :=
    inferInstanceAs (IsProper (pullback.snd M.toBase _))
  have hdim : RelativeDimensionLE 1 (M₀ ↘ Spec (.of (ResidueField R))) :=
    inferInstanceAs (RelativeDimensionLE 1 (pullback.snd M.toBase _))
  refine IsNef.eulerDegree_nonneg ((relativeDimensionLE_iff_of_field _).mp hdim) ?_
  rw [← hj₀']
  exact ha.pullback_of_isClosedImmersion j₀

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] {a : LineBundleClass X}

/-- **Nefness is stable under generization.** Let `f : X ⟶ S` be a proper morphism to a locally
Noetherian scheme, and let `s ⤳ t` be a specialization of points of `S`. A line-bundle class on `X`
that is nef on the fibre over `t` is nef on the fibre over `s`. -/
theorem isNef_fiber_of_specializes [IsLocallyNoetherian S] {s t : S} (h : s ⤳ t)
    (ha : IsNef (S.residueField t) (f.fiberToSpecResidueField t) (pullback (f.fiberι t) a)) :
    IsNef (S.residueField s) (f.fiberToSpecResidueField s) (pullback (f.fiberι s) a) := by
  obtain rfl | hst := eq_or_ne s t
  · exact ha
  -- Realize the specialization by a discrete valuation ring `V` of `κ(s)`.
  obtain ⟨V, g, _, hg, ht⟩ :=
    Scheme.exists_isDiscreteValuationRing_of_specializes (K := S.residueField s) h hst
  let π := pullback.fst f g
  let f' := pullback.snd f g
  have sq : IsPullback π f' f g := .of_hasPullback f g
  have hs : (Spec.map (CommRingCat.ofHom (algebraMap V (S.residueField s))) ≫ g)
      (closedPoint (S.residueField s)) = s :=
    (congr($hg (closedPoint (S.residueField s)))).trans <|
      (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply ..)
  have : IsLocalHom (CommRingCat.ofHom (residue V)).hom :=
    inferInstanceAs (IsLocalHom (residue V))
  have ht' : (Spec.map (CommRingCat.ofHom (algebraMap V (ResidueField V))) ≫ g)
      (closedPoint (ResidueField V)) = t :=
    (Scheme.Hom.comp_apply _ _ _).trans <|
      (congrArg g (Spec_closedPoint (f := CommRingCat.ofHom (residue V)))).trans ht
  have Hs := (isPullback_genericFiber V (S.residueField s) f').paste_horiz sq
  have Ht := (isPullback_specialFiber V f').paste_horiz sq
  rw [← isNef_pullback_iff_isNef_pullback_fiberι Ht ht', ← pullback_comp] at ha
  rw [← isNef_pullback_iff_isNef_pullback_fiberι Hs hs, ← pullback_comp]
  exact isNef_genericFiber_of_isNef_specialFiber ha

/-- **Numerical triviality is stable under generization.** Let `f : X ⟶ S` be a proper morphism to a
locally Noetherian scheme, and let `s ⤳ t` be a specialization of points of `S`. A line-bundle class
on `X` that is numerically trivial on the fibre over `t` is numerically trivial on the fibre over
`s`. -/
theorem numericallyTrivial_fiber_of_specializes [IsLocallyNoetherian S] {s t : S} (h : s ⤳ t)
    (ha : NumericallyTrivial (S.residueField t) (f.fiberToSpecResidueField t)
      (pullback (f.fiberι t) a)) :
    NumericallyTrivial (S.residueField s) (f.fiberToSpecResidueField s)
      (pullback (f.fiberι s) a) := by
  rw [numericallyTrivial_iff_isNef_and_isNef_inv, ← pullback_inv] at ha ⊢
  exact ⟨isNef_fiber_of_specializes h ha.1, isNef_fiber_of_specializes h ha.2⟩

/-- **Relative nefness can be tested over closed points.** For a proper morphism `f : X ⟶ S` to a
locally Noetherian scheme, a line-bundle class on `X` is `f`-nef exactly when it is nef on the
fibres over the closed points of `S`. -/
theorem isRelNef_iff_forall_isClosed [IsLocallyNoetherian S] :
    IsRelNef f a ↔ ∀ s : S, IsClosed ({s} : Set S) →
      IsNef (S.residueField s) (f.fiberToSpecResidueField s) (pullback (f.fiberι s) a) := by
  refine ⟨fun h s _ ↦ (isRelNef_iff f a).mp h s, fun h ↦ (isRelNef_iff f a).mpr fun s ↦ ?_⟩
  obtain ⟨t, hst, ht⟩ := Scheme.exists_specializes_closedPoint s
  exact isNef_fiber_of_specializes hst (h t ht)

/-- **Relative numerical triviality can be tested over closed points.** For a proper morphism
`f : X ⟶ S` to a locally Noetherian scheme, a line-bundle class on `X` is numerically trivial over
`S` exactly when it is numerically trivial on the fibres over the closed points of `S`. -/
theorem relNumericallyTrivial_iff_forall_isClosed [IsLocallyNoetherian S] :
    RelNumericallyTrivial f a ↔ ∀ s : S, IsClosed ({s} : Set S) →
      NumericallyTrivial (S.residueField s) (f.fiberToSpecResidueField s)
        (pullback (f.fiberι s) a) := by
  refine ⟨fun h s _ ↦ (relNumericallyTrivial_iff f a).mp h s,
    fun h ↦ (relNumericallyTrivial_iff f a).mpr fun s ↦ ?_⟩
  obtain ⟨t, hst, ht⟩ := Scheme.exists_specializes_closedPoint s
  exact numericallyTrivial_fiber_of_specializes hst (h t ht)

end TauCeti.AlgebraicGeometry.LineBundleClass
