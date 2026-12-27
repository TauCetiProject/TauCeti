/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.FieldTheory.Relrank
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.HigherDirectImage
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.GenericRank
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Pullback
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GenericFrame
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.Basic

/-!
# The projection formula for numerical intersection numbers

Let `f : X ⟶ Y` be a morphism of proper schemes over a field `k` and `(aᵢ)_{i ∈ ι}` a finite family
of line-bundle classes on `Y`. This file proves the projection formula for the numerical
intersection numbers of `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber`, for the
pullbacks `f^* aᵢ`. The morphism `f` is arbitrary: it need not be finite or flat.

If `X` is integral of dimension at most `|ι|`, `Y` is integral and `f` is dominant, then

`(∏ᵢ f^* aᵢ)_X = [K(X) : K(Y)] · (∏ᵢ aᵢ)_Y`

(`LineBundleClass.eulerIntersectionNumber_pullback_of_isDominant`).
In particular a birational `f` preserves the intersection numbers of a family of classes
(`LineBundleClass.eulerIntersectionNumber_pullback_of_isIso_functionFieldMap`),
so they may be computed on any proper birational model.
For an arbitrary `f`, a point `x` of `X` whose closure `V` has dimension at most `|ι|`, and `W` the
closure of `f x`, both with their reduced structure,

`(∏ᵢ f^* aᵢ · V) = [κ(x) : κ(f x)] · (∏ᵢ aᵢ · W)`

(`LineBundleClass.eulerIntersectionNumber_pullback_eq_residueDegree_mul`).
The degree is zero by convention when the extension is infinite. This is the case where `W` has
smaller dimension than `V`, and then the left side vanishes. More generally the intersection numbers
of the `f^* aᵢ` with every coherent module on `X` vanish as soon as the image of `f` has dimension
less than `|ι|` (`AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pullback_eq_zero_of_lt`).

The proof expresses the Euler characteristic of a twist by a pullback through higher direct images,
which gives `(∏ᵢ f^* aᵢ · M) = ∑_q (-1)^q (∏ᵢ aᵢ · R^q f_* M)` for coherent `M`. On an integral
scheme `Y` of dimension at most `|ι|`, the intersection number with a coherent module is its generic
rank times `(∏ᵢ aᵢ)_Y`. When `K(X)` is finite over `K(Y)`, the morphism `f` is finite over a
neighbourhood of the generic point of `Y`, so `R^q f_* 𝒪_X` has generic rank zero for `q > 0`,
and `f_* 𝒪_X` has generic rank `[K(X) : K(Y)]`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pullback_eq_finsum_higherDirectImage`:
  intersection numbers of pullbacks in terms of higher direct images.
* `AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pullback_eq_zero_of_lt`: vanishing when the
  image of `f` has dimension less than `|ι|`.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_genericRank_mul`: intersection
  numbers with a coherent module on an integral scheme.
* `LineBundleClass.eulerIntersectionNumber_pullback_of_isDominant`:
  the projection formula for a dominant morphism of integral schemes.
* `LineBundleClass.eulerIntersectionNumber_pullback_eq_residueDegree_mul`:
  the projection formula for the reduced closure of a point.

## References

* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL):
  Lemma 33.45.7 (0BET).
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
  (M : X.Modules) [M.IsFinitePresentation]

/-- **Intersection numbers of pullbacks and higher direct images.** For a morphism `f : X ⟶ Y` of
proper schemes over a field, line-bundle classes `aᵢ` on `Y` and a coherent `𝒪_X`-module `M`,
`(∏ᵢ f^* aᵢ · M) = ∑_q (-1)^q (∏ᵢ aᵢ · R^q f_* M)`. -/
theorem eulerIntersectionNumber_pullback_eq_finsum_higherDirectImage (a : ι → LineBundleClass Y) :
    Modules.eulerIntersectionNumber k M (fun i ↦ LineBundleClass.pullback f (a i)) =
      ∑ᶠ q : ℕ, (-1) ^ q *
        Modules.eulerIntersectionNumber k ((f.higherDirectImage q).obj M) a := by
  have := f.isProper_of_isOver (Spec (.of k))
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨N, hN⟩ := f.exists_isZero_higherDirectImage
  -- All sums over `q` are sums over `q < N`.
  have hsum (g : ℕ → ℤ) (hg : ∀ q, N ≤ q → g q = 0) :
      ∑ᶠ q, g q = ∑ q ∈ Finset.range N, g q :=
    finsum_eq_sum_of_support_subset _ fun q hq ↦ by
      by_contra h
      exact hq (hg q (by simpa using h))
  rw [hsum _ fun q hq ↦ ?_]
  · simp only [Modules.eulerIntersectionNumber_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [← LineBundleClass.pullbackHom_apply, ← map_prod]
    rw [LineBundleClass.pullbackHom_apply,
      f.twistedEulerChar_pullback_eq_finsum_higherDirectImage k,
      hsum _ fun q hq ↦ by rw [Modules.twistedEulerChar_of_isZero k (hN M q hq), mul_zero],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  · simp only [Modules.eulerIntersectionNumber_eq_sum,
      Modules.twistedEulerChar_of_isZero k (hN M q hq), mul_zero, Finset.sum_const_zero]

/-- **Vanishing when the dimension of the image is too small.** Let `f : X ⟶ Y` be a morphism of
proper schemes over a field whose image has dimension less than `|ι|`. Then the intersection number
`(∏ᵢ f^* aᵢ · M)` vanishes for all line-bundle classes `aᵢ` on `Y` and every coherent
`𝒪_X`-module `M`. -/
theorem eulerIntersectionNumber_pullback_eq_zero_of_lt
    (hf : topologicalKrullDim (Set.range f) < Fintype.card ι) (a : ι → LineBundleClass Y) :
    Modules.eulerIntersectionNumber k M (fun i ↦ LineBundleClass.pullback f (a i)) = 0 := by
  have := f.isProper_of_isOver (Spec (.of k))
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  rw [f.eulerIntersectionNumber_pullback_eq_finsum_higherDirectImage k]
  refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
  have := f.isFinitePresentation_higherDirectImage_of_isProper M q
  have hsub := f.setOf_nontrivial_stalk_higherDirectImage_subset M q
  rw [f.isClosedMap.isClosed_range.closure_eq] at hsub
  rw [Modules.eulerIntersectionNumber_eq_zero_of_lt k
    ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans_lt hf) a,
    mul_zero]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]

/-- **Intersection numbers with a coherent module on an integral scheme.** On an integral scheme
`X`, proper over a field, of dimension at most `|ι|`, the intersection numbers with a coherent
module `M` are its generic rank times those of `𝒪_X`. -/
theorem eulerIntersectionNumber_eq_genericRank_mul (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (M : X.Modules) [M.IsFinitePresentation] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a =
      M.genericRank * LineBundleClass.eulerIntersectionNumber k a := by
  obtain ⟨U, hU, hηU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint X))
  obtain ⟨b, hb, ⟨B⟩⟩ := M.exists_basicOpen_basis_genericRank hU hηU
  refine eulerIntersectionNumber_eq_mul_of_basis k hX M (hU.basicOpen b) (fun C hC ↦ ?_) B a
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
  exact ⟨genericPoint X, by simp [hC], hb⟩

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

/-- **Vanishing when the dimension of the image is too small.** If the image of a morphism
`f : X ⟶ Y` of proper schemes over a field has dimension less than `|ι|`, then
`(∏ᵢ f^* aᵢ)_X = 0` for all line-bundle classes `aᵢ` on `Y`. -/
theorem eulerIntersectionNumber_pullback_eq_zero_of_lt
    (hf : topologicalKrullDim (Set.range f) < Fintype.card ι) (a : ι → LineBundleClass Y) :
    eulerIntersectionNumber k (fun i ↦ pullback f (a i)) = 0 := by
  rw [eulerIntersectionNumber_def]
  exact f.eulerIntersectionNumber_pullback_eq_zero_of_lt k _ hf a

section Dominant

variable [IsIntegral X] [IsIntegral Y] [IsDominant f]

/-- **The projection formula for a dominant morphism of integral schemes.** Let `f : X ⟶ Y` be a
dominant morphism of integral schemes, proper over a field `k`, with `X` of dimension at most `|ι|`.
Then for all line-bundle classes `aᵢ` on `Y`,

`(∏ᵢ f^* aᵢ)_X = [K(X) : f^* K(Y)] · (∏ᵢ aᵢ)_Y`.

If `K(X)` is infinite over `K(Y)`, that is, if `Y` has smaller dimension than `X`, the degree is
zero by convention, and both sides vanish. -/
@[stacks 0BET]
theorem eulerIntersectionNumber_pullback_of_isDominant
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass Y) :
    eulerIntersectionNumber k (fun i ↦ pullback f (a i)) =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField *
        eulerIntersectionNumber k a := by
  have := f.isProper_of_isOver (Spec (.of k))
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have hsurj : Function.Surjective f := by
    rw [← Set.range_eq_univ, ← f.isClosedMap.isClosed_range.closure_eq, f.denseRange.closure_eq]
  have hYX : topologicalKrullDim Y ≤ topologicalKrullDim X :=
    f.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective hsurj
  obtain hY | hY := (hYX.trans hX).lt_or_eq
  · -- The dimension of `Y` is less than `|ι|`, and both sides vanish.
    rw [eulerIntersectionNumber_eq_zero_of_lt k hY, mul_zero,
      eulerIntersectionNumber_pullback_eq_zero_of_lt k f
        ((topologicalKrullDim_subspace_le Y _).trans_lt hY)]
  -- The dimensions of `X` and `Y` agree, so `K(X)` is finite over `K(Y)`.
  have hfin := f.finite_functionFieldMap_of_topologicalKrullDim_eq k
    ((hX.trans hY.ge).antisymm hYX)
  have : (𝟙_ X.Modules).IsFinitePresentation :=
    inferInstanceAs ((SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation)
  rw [eulerIntersectionNumber_def, Scheme.Modules.eulerIntersectionNumber_congr
    (InvertibleSheaf.trivialObjIsoUnit X),
    f.eulerIntersectionNumber_pullback_eq_finsum_higherDirectImage k, finsum_eq_single _ 0]
  · have := f.isFinitePresentation_pushforward_of_isProper (𝟙_ X.Modules)
    rw [pow_zero, one_mul, Scheme.Modules.eulerIntersectionNumber_congr
      (f.higherDirectImageZeroIso.app (𝟙_ X.Modules)),
      Scheme.Modules.eulerIntersectionNumber_eq_genericRank_mul k hY.le,
      f.genericRank_pushforward_unit hfin]
  · intro q hq
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    have := f.isFinitePresentation_higherDirectImage_of_isProper (𝟙_ X.Modules) (q + 1)
    rw [Scheme.Modules.eulerIntersectionNumber_eq_genericRank_mul k hY.le,
      f.genericRank_higherDirectImage_succ hfin, Nat.cast_zero, zero_mul, mul_zero]

/-- **Birational invariance.** Let `f : X ⟶ Y` be a birational morphism of integral schemes, proper
over a field, of dimension at most `|ι|`. Then the classes `aᵢ` on `Y` have the same intersection
number as their pullbacks to `X`. -/
theorem eulerIntersectionNumber_pullback_of_isIso_functionFieldMap [IsIso f.functionFieldMap]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass Y) :
    eulerIntersectionNumber k (fun i ↦ pullback f (a i)) = eulerIntersectionNumber k a := by
  have h : f.functionFieldMap.hom.fieldRange = ⊤ :=
    RingHom.fieldRange_eq_top_iff.2 (ConcreteCategory.bijective_of_isIso f.functionFieldMap).2
  rw [eulerIntersectionNumber_pullback_of_isDominant k f hX, h,
    ← Subfield.relfinrank_top_right, Subfield.relfinrank_top_left, Nat.cast_one, one_mul]

end Dominant

open AlgebraicGeometry.Scheme.IdealSheafData

/-- **The projection formula for the closure of a point.** Let `f : X ⟶ Y` be a morphism of proper
schemes over a field `k`, and `x` a point of `X`. Let `V` and `W` be the reduced closures of `x` and
of `f x`, and suppose that `V` has dimension at most `|ι|`. Then for all line-bundle classes `aᵢ`
on `Y`,

`(∏ᵢ f^* aᵢ · V) = [κ(x) : κ(f x)] · (∏ᵢ aᵢ · W)`.

If `W` has smaller dimension than `V`, the extension of residue fields is infinite, its degree is
zero by convention, and the left side vanishes. -/
@[stacks 0BET]
theorem eulerIntersectionNumber_pullback_eq_residueDegree_mul (x : X)
    (hx : topologicalKrullDim (closure {x}) ≤ Fintype.card ι) (a : ι → LineBundleClass Y) :
    eulerIntersectionNumber k (fun i ↦
        pullback (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι (pullback f (a i))) =
      f.residueDegree x * eulerIntersectionNumber k (fun i ↦
        pullback (vanishingIdeal ⟨closure {f x}, isClosed_closure⟩).subschemeι (a i)) := by
  set I := vanishingIdeal (⟨closure {x}, isClosed_closure⟩ : Closeds X)
  set J := vanishingIdeal (⟨closure {f x}, isClosed_closure⟩ : Closeds Y)
  -- `f` restricts to a dominant morphism `g` from the reduced closure of `x` to that of `f x`.
  have hle : J ≤ I.map f :=
    vanishingIdeal_le_map_vanishingIdeal f ((Set.mapsTo_singleton.mpr rfl).closure f.continuous)
  let g := subschemeMap I J f hle
  have hg : g ≫ J.subschemeι = I.subschemeι ≫ f := subschemeMap_subschemeι I J f hle
  have : g.IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over J.subschemeι, ← Category.assoc, hg]
    simp⟩
  have : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [over_eq_subschemeι_comp]; infer_instance
  have : IsProper (J.subscheme ↘ Spec (.of k)) := by
    rw [over_eq_subschemeι_comp]; infer_instance
  have : IsDominant g := isDominant_subschemeMap_vanishingIdeal_closure_singleton f rfl hle
  have hI : topologicalKrullDim I.subscheme ≤ Fintype.card ι := by
    refine le_trans ?_ hx
    have hr : Set.range I.subschemeι = closure {x} := by
      simp [I]
    exact (I.subschemeι.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hr)).isInducing.topologicalKrullDim_le
  have h := eulerIntersectionNumber_pullback_of_isDominant k g hI
    fun i ↦ pullback J.subschemeι (a i)
  rw [g.finrank_fieldRange_functionFieldMap_eq_residueDegree,
    Scheme.Hom.residueDegree_eq_of_comp_eq hg,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton] at h
  rw [← h]
  simp only [pullback_comp, hg]

end TauCeti.AlgebraicGeometry.LineBundleClass
