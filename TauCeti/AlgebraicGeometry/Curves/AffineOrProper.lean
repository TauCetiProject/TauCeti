/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AffineOpen
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.NormalCurve
import TauCeti.AlgebraicGeometry.Normalization.Affine
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# A curve is affine or proper

Let `X` be a curve over a field `k`: an integral scheme, separated and locally of finite type over
`k`, of dimension one. Then `X` is either affine and not proper over `k`, or proper over `k` and
not affine (`AlgebraicGeometry.Scheme.isAffine_or_isProper`). The two cases exclude each other
because a proper affine integral scheme over a field is a point
(`AlgebraicGeometry.Scheme.IsCurveOver.not_isAffine`); the content is that a curve which is not
proper is affine (`AlgebraicGeometry.Scheme.isAffine_of_not_isProper`, which allows dimension at
most one, a point being affine). Quasi-compactness need not be assumed: it follows, since an affine
scheme is quasi-compact.

The proof has two steps.

* **The normal case.** A normal curve `X` is an open subscheme of the two-chart model `X_F` of its
  function field `F`, the regular proper curve obtained by normalizing the projective line in `F`
  (`AlgebraicGeometry.Scheme.exists_isOpenImmersion_twoChartModel`). If `X` is not proper, it is
  not all of `X_F`, so it is affine
  (`TauCeti.AlgebraicGeometry.twoChartModel.isAffineOpen_of_ne_top`).
* **Reduction to the normal case.** The normalization `X^ν` of `X` in its function field is a
  finite modification of `X`, normal and again a curve over `k`. It is affine exactly when `X` is
  (`AlgebraicGeometry.Scheme.isAffine_iff_isAffine_normalization`, Chevalley's theorem for finite
  modifications in dimension at most one), and it is not proper when `X` is not: `X^ν ⟶ X` is
  surjective, so universal closedness of `X^ν` over `k` descends to `X`.

As a consequence, every open subset other than the whole curve is affine
(`AlgebraicGeometry.Scheme.isAffineOpen_of_ne_top_of_topologicalKrullDim_le_one`): it is a curve
which is not proper, since its inclusion would otherwise have closed image. On a proper curve,
possibly singular, this says that the complement of a nonempty finite set of closed points is
affine.

## Main results

* `AlgebraicGeometry.Scheme.isAffine_of_not_isProper`: a curve which is not proper is affine.
* `AlgebraicGeometry.Scheme.isAffine_or_isProper`: **a curve is affine and not proper, or proper
  and not affine**.
* `AlgebraicGeometry.Scheme.isAffineOpen_of_ne_top_of_topologicalKrullDim_le_one`: an open subset
  of a curve other than the whole curve is affine.

## References

* [Stacks Project, Lemma 33.43.4](https://stacks.math.columbia.edu/tag/0A26) (a curve with no
  proper component is affine, by reduction to the normal case) and
  [Lemma 33.43.10](https://stacks.math.columbia.edu/tag/0A27).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercises III.3.5 and IV.1.3.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- A normal curve which is not proper is affine: it is an open subscheme of the two-chart model of
its function field other than the whole model. This is the normal case of
`isAffine_of_not_isProper`. -/
private theorem isAffine_of_isNormalScheme_of_not_isProper [IsNormalScheme X]
    (hX : topologicalKrullDim X = 1) (hP : ¬ IsProper (X ↘ Spec (.of k))) : IsAffine X := by
  obtain ⟨x, hxt, φ, _, _⟩ :=
    exists_isOpenImmersion_twoChartModel ((isFunctionField_functionField_iff k).2 hX)
  have hne : φ.opensRange ≠ ⊤ := fun htop ↦ hP <| by
    have : IsIso φ := isIso_of_isOpenImmersion_of_opensRange_eq_top φ htop
    rw [← comp_over (f := φ) (S := Spec (.of k))]
    infer_instance
  have : IsAffine φ.opensRange := twoChartModel.isAffineOpen_of_ne_top hxt hne
  exact .of_isIso φ.isoOpensRange.hom

/-- An integral scheme of dimension zero is a point, hence its own affine neighbourhood. -/
private theorem isAffine_of_topologicalKrullDim_lt_one (hX : topologicalKrullDim X < 1) :
    IsAffine X := by
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    (WithBot.coe_le_coe.mpr (zero_le : (0 : ℕ∞) ≤ _)).trans
      (coheight_le_topologicalKrullDim (Classical.arbitrary X))
  have : Subsingleton X := topologicalKrullDim_eq_zero_iff_subsingleton.mp <|
    le_antisymm (ENat.WithBot.lt_add_one_iff (m := 0).mp (by simpa using hX)) h0
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun y _ ↦ Subsingleton.elim x y ▸ hxU
  have : IsAffine (⊤ : X.Opens) := hU
  exact .of_isIso X.topIso.inv

/-- **A curve which is not proper is affine**: an integral scheme of dimension at most one,
separated and locally of finite type over a field `k`, which is not proper over `k`, is affine.
Stacks, Lemma 33.43.4 (0A26). -/
theorem isAffine_of_not_isProper (hX : topologicalKrullDim X ≤ 1)
    (hP : ¬ IsProper (X ↘ Spec (.of k))) : IsAffine X := by
  obtain hX | hX := hX.eq_or_lt
  swap
  · exact isAffine_of_topologicalKrullDim_lt_one X hX
  -- The normalization `X^ν ⟶ X` in the function field, with `X^ν` over `k` through `X`.
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (X ↘ Spec (.of k))
  let _ : (X.fromSpecStalk (genericPoint X)).normalization.Over (Spec (.of k)) :=
    ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : IsSeparated ((X.fromSpecStalk (genericPoint X)).normalization ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (ν ≫ X ↘ Spec (.of k)))
  have : LocallyOfFiniteType ((X.fromSpecStalk (genericPoint X)).normalization ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ X ↘ Spec (.of k)))
  have : IsNormalScheme (X.fromSpecStalk (genericPoint X)).normalization :=
    isNormalScheme_normalization_of_field (K := X.functionField) _
  rw [isAffine_iff_isAffine_normalization X k hX.le]
  -- `X^ν` is a normal curve over `k`, birational to `X`.
  have hdim : topologicalKrullDim (X.fromSpecStalk (genericPoint X)).normalization = 1 := by
    rw [(IsModification.birational ν).topologicalKrullDim_eq_of_locallyOfFiniteType
      (ν ≫ X ↘ Spec (.of k)) (X ↘ Spec (.of k)), hX]
  -- If `X^ν` were proper over `k`, then so would be `X`, as `ν` is surjective.
  refine isAffine_of_isNormalScheme_of_not_isProper k _ hdim fun hν ↦ hP ?_
  have : UniversallyClosed (ν ≫ X ↘ Spec (.of k)) := hν.toUniversallyClosed
  have := UniversallyClosed.of_comp_surjective ν (X ↘ Spec (.of k))
  exact {}

/-- **A curve is affine or proper, and not both**: an integral scheme of dimension one, separated
and locally of finite type over a field `k`, is either affine and not proper over `k`, or proper
over `k` and not affine. Stacks, Lemmas 33.43.4 (0A26) and 33.43.10 (0A27). -/
theorem isAffine_or_isProper (hX : topologicalKrullDim X = 1) :
    (IsAffine X ∧ ¬ IsProper (X ↘ Spec (.of k))) ∨
      (¬ IsAffine X ∧ IsProper (X ↘ Spec (.of k))) := by
  by_cases hP : IsProper (X ↘ Spec (.of k))
  · have : X.IsCurveOver k := isCurveOver_iff.mpr ⟨inferInstance, hP, hX⟩
    exact .inr ⟨IsCurveOver.not_isAffine k X, hP⟩
  · exact .inl ⟨isAffine_of_not_isProper k X hX.le hP, hP⟩

include k in
/-- **An open subset other than the whole curve is affine**: on an integral scheme of dimension at
most one, separated and locally of finite type over a field `k`, every open subset other than the
whole scheme is affine. For a proper curve, possibly singular, this says that the complement of a
nonempty finite set of closed points is affine. -/
theorem isAffineOpen_of_ne_top_of_topologicalKrullDim_le_one
    (hX : topologicalKrullDim X ≤ 1) {W : X.Opens} (hW : W ≠ ⊤) : IsAffineOpen W := by
  by_cases hW0 : (W : Set X).Nonempty
  swap
  · rw [(TopologicalSpace.Opens.not_nonempty_iff_eq_bot W).mp hW0]
    exact isAffineOpen_bot X
  have : Nonempty W := hW0.to_subtype
  have : IsIntegral W := isIntegral_of_isOpenImmersion W.ι
  have : IsSeparated (W.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (W.ι ≫ X ↘ Spec (.of k)))
  have : LocallyOfFiniteType (W.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ X ↘ Spec (.of k)))
  have : Nonempty (W : Set X) := hW0.to_subtype
  have hdim : topologicalKrullDim W ≤ 1 :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (X ↘ Spec (.of k))
      W.isOpen.isOpenEmbedding_subtypeVal).trans_le hX
  -- If `W` were proper over `k`, its image would be closed, hence all of the connected `X`.
  refine isAffine_of_not_isProper k W hdim fun hP ↦ hW ?_
  have : UniversallyClosed (W.ι ≫ X ↘ Spec (.of k)) := hP.toUniversallyClosed
  have := UniversallyClosed.of_comp_of_isSeparated W.ι (X ↘ Spec (.of k))
  have hcl : IsClosed (W : Set X) := by
    rw [← Scheme.Opens.range_ι]
    exact W.ι.isClosedMap.isClosed_range
  exact SetLike.coe_injective (isClopen_iff.mp ⟨hcl, W.isOpen⟩ |>.resolve_left hW0.ne_empty)

end AlgebraicGeometry.Scheme
