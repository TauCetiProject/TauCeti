/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Topology.ContinuousMap.Basic

/-!
# Evaluating a relative class through the points of a finite preimage

Let `N` be a compact topological `n`-manifold without boundary with an orientation `o`, let
`g : N → X` be continuous and `A ⊆ X`. A relative class `c ∈ Hⁿ(X, A; V)` gives an absolute
class `[c] ∈ Hⁿ(X; V)`, which vanishes on `A`; the Thom class of a tube around a submanifold,
extended to the ambient space, is of this form with `A` the complement of the core, and the Thom
class of a vector bundle is of this form with `X` the total space and `A` the complement of the
zero section. When `g⁻¹(X ∖ A)` is finite, the evaluation `⟨[c], g_*[N]⟩` only sees `g` near the
points of `g⁻¹(X ∖ A)`.

At a point `z` with an open neighbourhood `U` that `g` maps into `A` except at `z`, the map `g`
restricts to a map of pairs `(U, U ∖ {z}) ⟶ (X, A)`. The **local evaluation**
`o.localEval V c g z` (`TauCeti.HomologicalOrientation.localEval`) is the Kronecker pairing of the
pull-back of `c` along it with the local orientation `o z ∈ Hₙ(N, N ∖ {z}; ℤ)`, read in
`Hₙ(U, U ∖ {z}; ℤ)` through excision. It does not depend on `U`
(`TauCeti.HomologicalOrientation.localEval_eq`), it is `0` at points that `g` maps into `A`
(`TauCeti.HomologicalOrientation.localEval_of_mem`), and it is `0` by convention at points
without such a neighbourhood.

The evaluation is the sum of the local evaluations
(`TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`):

`⟨[c], g_*[N]⟩ = ∑_{z ∈ g⁻¹(X ∖ A)} o.localEval V c g z`.

The proof pulls `c` back along `g : (N, N ∖ g⁻¹(X ∖ A)) ⟶ (X, A)`, pairs it with the fundamental
class of `N` along the finite set `g⁻¹(X ∖ A)`, which is the image of `[N]`
(`TauCeti.HomologicalOrientation.singularHomologyπ_fundamentalClass`), and splits that class as the
sum of the local orientations at the points of `g⁻¹(X ∖ A)`
(`TauCeti.HomologicalOrientation.fundamentalClassOn_eq_sum_localOrientationAlong`).

For the Thom class of an oriented vector bundle `E` of rank `n` over `N`, a section `s` and
`A = E₀`, the local evaluations are the local indices of `s`
(`TauCeti.VectorBundleOrientation.sectionIndex`), and the formula is the Euler number as the sum
of the local indices
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`). For `c`
the class of `(X, X ∖ f(B))` given by a class of the Thom pair through a tube around
`f : B → X`, the formula evaluates the tubular extension
(`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval` in
`TauCeti.Topology.VectorBundle.Thom.Tube.Intersection`); for a Thom class, the local evaluations
are the terms one takes as the local intersection numbers of `g` with `f`.

## Main definitions

* `TauCeti.HomologicalOrientation.localEval`: the local evaluation of a relative class along a map
  at a point.

## Main results

* `TauCeti.HomologicalOrientation.localEval_eq`: the local evaluation in any isolating open
  neighbourhood.
* `TauCeti.HomologicalOrientation.localEval_of_mem`: the local evaluation vanishes at points
  that `g` maps into `A`.
* `TauCeti.HomologicalOrientation.localEval_of_frequently_notMem`: the local evaluation vanishes at
  points in every punctured neighbourhood of which `g` takes values outside `A`.
* `TauCeti.HomologicalOrientation.localEval_neg` and
  `TauCeti.HomologicalOrientation.localEval_neg_class`: reversing the orientation of `N` or
  negating `c` negates the local evaluation.
* `TauCeti.HomologicalOrientation.localEval_zero_class` and
  `TauCeti.HomologicalOrientation.localEval_add_class`: the local evaluation is additive in `c`,
  and commutes with integer multiples (`TauCeti.HomologicalOrientation.localEval_zsmul_class`).
* `TauCeti.HomologicalOrientation.singularKronecker_fundamentalClassOn_eq_sum_localEval`: on a
  manifold that need not be compact, the pairing of `g^* c` with the fundamental class along a
  finite set containing `g⁻¹(X ∖ A)` is the sum of the local evaluations over that set.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`: the
  evaluation on `g_*[N]` is the sum of the local evaluations over the finite set `g⁻¹(X ∖ A)`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_id_singularCohomologyπ_compl_singleton`: a
  class of `Hⁿ(N, N ∖ {z}; V)` is evaluated on `[N]` by its local evaluation at `z`.

## Implementation notes

The manifold and the target space live in `Type` and homology has the integral coefficients
`ModuleCat.of ℤ (ULift ℤ)`, as for `TauCeti.HomologicalOrientation.fundamentalClass`; the values
`V` are an arbitrary abelian group.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (fundamental classes along compact sets, Lemma 3.27).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (intersection numbers as sums of local intersection numbers).
-/

public section

noncomputable section

open CategoryTheory Filter Module Set Topology

/-- A map `g` sending an open set `U` into `A` except at `z` restricts to a map of pairs
`(U, U ∖ {z}) ⟶ (X, A)`. -/
theorem ContinuousMap.mapsTo_restrict_compl_singleton {N X : Type} [TopologicalSpace N]
    [TopologicalSpace X] (g : C(N, X)) {A : Set X} {z : N} {U : Set N} (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∉ A → x = z) :
    MapsTo (TopCat.ofHom (g.restrict U)) ({⟨z, hz⟩}ᶜ : Set (TopCat.of U)) (A : Set (TopCat.of X)) :=
  fun x hx ↦ by_contra fun hgx ↦ hx (Subtype.ext (hUz x.val x.property hgx))

namespace TauCeti

namespace HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E N] {n : ℕ} (o : HomologicalOrientation N E n)
  {X : Type} [TopologicalSpace X] {A : Set X} (V : ModuleCat.{0} ℤ)
  (c : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) (g : C(N, X))

/-- The pairing defining the local evaluation of `c` along `g` at `z`, in an open neighbourhood `U`
of `z` that `g` maps into `A` except at `z`. -/
private def evalOn {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∉ A → x = z) : V :=
  ((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ n
    (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap _ (g.mapsTo_restrict_compl_singleton hz hUz)) n c)).hom
    ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
      hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv (o z).val)

/-- The pairing along a neighbourhood does not change when the neighbourhood shrinks. -/
private theorem evalOn_of_subset {z : N} {U U' : Set N} (hU : IsOpen U) (hU' : IsOpen U')
    (hz : z ∈ U') (hU'U : U' ⊆ U) (hUz : ∀ x ∈ U, g x ∉ A → x = z) :
    evalOn o V c g hU' hz (fun x hx ↦ hUz x (hU'U hx)) = evalOn o V c g hU (hU'U hz) hUz := by
  have hi : ContinuousMap.inclusion hU'U ⁻¹' {⟨z, hU'U hz⟩} ⊆ {⟨z, hz⟩} :=
    (ContinuousMap.preimage_inclusion_singleton hU'U ⟨z, hz⟩).subset
  -- The excision isomorphisms of `U'` and `U` are compatible with the inclusion `U' ⊆ U`.
  have hexc := hU.localHomologyMap_inclusion_localOrientationEquiv_symm hU' hU'U hz (o z) hi
  simp only [Topology.IsOpenEmbedding.coe_localOrientationEquiv_symm] at hexc
  simp only [evalOn]
  rw [← hexc, localHomologyMap_def]
  conv_rhs => rw [← ModuleCat.comp_apply, ← TopPair.singularKronecker_naturality,
    ← TopPair.singularCohomologyMap_comp_apply]
  -- `g` restricted to `U`, composed with the inclusion `U' ⊆ U`, is `g` restricted to `U'`; both
  -- sides are the same function on `U'`, so this holds by `rfl`.
  rw [TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
    (g.mapsTo_restrict_compl_singleton hz fun x hx ↦ hUz x (hU'U hx)) rfl]

/-- Let `g` map the complement of `S ⊆ N` into `A`. The local orientation at `z`, read through
excision in an open neighbourhood `U` of `z` and pushed into `Hₙ(N, N ∖ S)`, paired with the
pull-back of `c` along `g : (N, N ∖ S) ⟶ (X, A)`, is the pairing defining the local evaluation at
`z`. -/
private theorem singularKronecker_localOrientationAlong {S : Set N}
    (hgA : MapsTo (TopCat.ofHom g) (Sᶜ : Set (TopCat.of N)) (A : Set (TopCat.of X)))
    {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U) (hUS : ∀ x ∈ U, x ∈ S → x = z) :
    ((TopPair.ofSubset (Sᶜ : Set (TopCat.of N))).singularKronecker ℤ n
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap _ hgA) n c)).hom
        (o.localOrientationAlong hU hz hUS) =
      evalOn o V c g hU hz (fun x hx hgx ↦ hUS x hx (by_contra fun hxS ↦ hgx (hgA hxS))) := by
  rw [localOrientationAlong_def, localHomologyMap_def (ModuleCat.of ℤ (ULift.{0} ℤ))
    ⟨Subtype.val, continuous_subtypeVal⟩ (S := {(⟨z, hz⟩ : U)}) (T := S)
    (fun x (hx : x.val ∈ S) ↦ Subtype.ext (hUS x.val x.property hx)),
    ← ModuleCat.comp_apply, ← TopPair.singularKronecker_naturality,
    ← TopPair.singularCohomologyMap_comp_apply,
    -- `g` composed with the inclusion of `U` is `g` restricted to `U`; both sides are the same
    -- function on `U`, so this holds by `rfl`.
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
      (g.mapsTo_restrict_compl_singleton hz
        fun x hx hgx ↦ hUS x hx (by_contra fun hxS ↦ hgx (hgA hxS))) rfl, evalOn]

open Classical in
/-- **The local evaluation of a relative class along a map.** Let `c ∈ Hⁿ(X, A; V)` and
`g : N → X` for an oriented `n`-manifold `N`. If `z` has an open neighbourhood `U` that `g` maps
into `A` except at `z`, then `g` restricts to a map of pairs `(U, U ∖ {z}) ⟶ (X, A)`, and the
local evaluation of `c` along `g` at `z` is the Kronecker pairing of the pull-back of `c` along it
with the local orientation `o z ∈ Hₙ(N, N ∖ {z}; ℤ)`, read in `Hₙ(U, U ∖ {z}; ℤ)` through excision.
It does not depend on `U` (`TauCeti.HomologicalOrientation.localEval_eq`). At a point without such
a neighbourhood it is `0` by convention. -/
def localEval (z : N) : V :=
  if h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z then
    evalOn o V c g h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2
  else 0

/-- At a point without an open neighbourhood that `g` maps into `A` except at that point, the local
evaluation is `0`. -/
theorem localEval_of_not_isolated {z : N}
    (h : ¬ ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z) : o.localEval V c g z = 0 :=
  dite_eq_right h

/-- **The local evaluation vanishes at a point which is not isolated** among the points that `g`
sends outside `A`. -/
theorem localEval_of_frequently_notMem {z : N} (h : ∃ᶠ x in 𝓝[≠] z, g x ∉ A) :
    o.localEval V c g z = 0 := by
  refine o.localEval_of_not_isolated V c g ?_
  rintro ⟨U, hU, hz, hUz⟩
  refine h (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [hU.mem_nhds hz] with x hx hxz hgx
  exact hxz (hUz x hx hgx)

/-- **The local evaluation along any isolating neighbourhood.** For an open neighbourhood `U` of `z`
that `g` maps into `A` except at `z`, the local evaluation of `c` along `g` at `z` is the Kronecker
pairing of the pull-back of `c` along `g : (U, U ∖ {z}) ⟶ (X, A)` with the local orientation
`o z`, read in `Hₙ(U, U ∖ {z}; ℤ)` through excision. -/
theorem localEval_eq {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∉ A → x = z) :
    o.localEval V c g z =
      ((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ n
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap _ (g.mapsTo_restrict_compl_singleton hz hUz)) n c)).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv (o z).val) := by
  have h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z := ⟨U, hU, hz, hUz⟩
  obtain ⟨hU₀, hz₀, hU₀z⟩ := h.choose_spec
  rw [localEval, dite_eq_left h, ← evalOn_of_subset o V c g hU₀ (hU₀.inter hU) ⟨hz₀, hz⟩
    inter_subset_left hU₀z, evalOn_of_subset o V c g hU (hU₀.inter hU) ⟨hz₀, hz⟩
    inter_subset_right hUz, evalOn]

/-- **The local evaluation vanishes off the preimage**: at a point that `g` maps into `A`, the
local evaluation is `0`. -/
theorem localEval_of_mem {z : N} (hz : g z ∈ A) : o.localEval V c g z = 0 := by
  by_cases hU : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z
  · obtain ⟨U, hU, hzU, hUz⟩ := hU
    -- Every point of `U` is mapped into `A`, so `g` is a map of pairs `(U, U) ⟶ (X, A)`, and the
    -- local orientation is paired through `Hₙ(U, U) = 0`.
    have h₀ : MapsTo (TopCat.ofHom (g.restrict U))
        ((∅ : Set U)ᶜ : Set (TopCat.of U)) (A : Set (TopCat.of X)) :=
      fun x _ ↦ by_contra fun hx ↦ by
        obtain rfl : x = ⟨z, hzU⟩ := Subtype.ext (hUz x.val x.property hx)
        exact hx hz
    have h₁ : MapsTo (𝟙 (TopCat.of U)) ({⟨z, hzU⟩}ᶜ : Set (TopCat.of U))
        ((∅ : Set U)ᶜ : Set (TopCat.of U)) :=
      fun x _ ↦ notMem_empty x
    rw [localEval_eq o V c g hU hzU hUz, ← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq h₁ h₀
      _ (Category.id_comp _), TopPair.singularCohomologyMap_comp_apply,
      TopPair.singularKronecker_naturality,
      (isZero_localHomology_empty _ n).eq_zero_of_tgt (TopPair.singularHomologyMap _ _ _),
      Limits.zero_comp]
    simp
  · exact o.localEval_of_not_isolated V c g hU

/-- **Reversing the orientation of the manifold negates the local evaluation.** -/
@[simp]
theorem localEval_neg (z : N) : (-o).localEval V c g z = -o.localEval V c g z := by
  by_cases h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z
  · obtain ⟨U, hU, hz, hUz⟩ := h
    rw [localEval_eq (-o) V c g hU hz hUz, localEval_eq o V c g hU hz hUz, neg_apply,
      LocalOrientation.coe_neg, map_neg, map_neg]
  · rw [localEval_of_not_isolated _ _ _ _ h, localEval_of_not_isolated _ _ _ _ h, neg_zero]

/-- **Negating the class negates the local evaluation.** -/
@[simp]
theorem localEval_neg_class (z : N) : o.localEval V (-c) g z = -o.localEval V c g z := by
  by_cases h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z
  · obtain ⟨U, hU, hz, hUz⟩ := h
    rw [localEval_eq o V (-c) g hU hz hUz, localEval_eq o V c g hU hz hUz, map_neg, map_neg,
      ModuleCat.hom_neg, LinearMap.neg_apply]
  · rw [localEval_of_not_isolated _ _ _ _ h, localEval_of_not_isolated _ _ _ _ h, neg_zero]

/-- **The local evaluation of the zero class is `0`.** -/
@[simp]
theorem localEval_zero_class (z : N) : o.localEval (A := A) V 0 g z = 0 := by
  by_cases h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z
  · obtain ⟨U, hU, hz, hUz⟩ := h
    rw [localEval_eq o V 0 g hU hz hUz, map_zero, map_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  · exact localEval_of_not_isolated _ _ _ _ h

/-- **The local evaluation is additive in the class.** -/
@[simp]
theorem localEval_add_class
    (c' : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) (z : N) :
    o.localEval V (c + c') g z = o.localEval V c g z + o.localEval V c' g z := by
  by_cases h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∉ A → x = z
  · obtain ⟨U, hU, hz, hUz⟩ := h
    rw [localEval_eq o V (c + c') g hU hz hUz, localEval_eq o V c g hU hz hUz,
      localEval_eq o V c' g hU hz hUz, map_add, map_add, ModuleCat.hom_add, LinearMap.add_apply]
  · rw [localEval_of_not_isolated _ _ _ _ h, localEval_of_not_isolated _ _ _ _ h,
      localEval_of_not_isolated _ _ _ _ h, add_zero]

/-- **The local evaluation commutes with integer multiples of the class.** -/
@[simp]
theorem localEval_zsmul_class (k : ℤ) (z : N) :
    o.localEval V (k • c) g z = k • o.localEval V c g z :=
  map_zsmul (AddMonoidHom.mk' (fun c ↦ o.localEval (A := A) V c g z)
    fun c c' ↦ o.localEval_add_class V c g c' z) k c

/-- **The pairing with a fundamental class along a finite set is the sum of the local evaluations.**
Let `N` be a manifold of dimension `n` with orientation `o`, not necessarily compact, let
`g : N → X` map the complement of a finite set `S` into `A`, and let `c ∈ Hⁿ(X, A; V)`. The pairing
of `g^* c ∈ Hⁿ(N, N ∖ S; V)` with the fundamental class of `N` along `S` is the sum over `z ∈ S` of
the local evaluations of `c` along `g` at `z`. -/
theorem singularKronecker_fundamentalClassOn_eq_sum_localEval (hn : finrank ℝ E = n) {S : Set N}
    (hS : S.Finite)
    (hgA : MapsTo (TopCat.ofHom g) (Sᶜ : Set (TopCat.of N)) (A : Set (TopCat.of X))) :
    ((TopPair.ofSubset (Sᶜ : Set (TopCat.of N))).singularKronecker ℤ n
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap _ hgA) n c)).hom
        (o.fundamentalClassOn hn hS.isCompact) = ∑ z ∈ hS.toFinset, o.localEval V c g z := by
  -- Each point `z` of `S` is the only one in its open neighbourhood `(S ∖ {z})ᶜ`, and the
  -- fundamental class along `S` is the sum of the local orientations at its points, read in these
  -- neighbourhoods.
  have hU : ∀ z, IsOpen (S \ {z})ᶜ := fun _ ↦ hS.sdiff.isClosed.isOpen_compl
  have hzU : ∀ z, z ∈ (S \ {z})ᶜ := fun _ h ↦ h.2 rfl
  have hUS : ∀ z, ∀ x ∈ (S \ {z})ᶜ, x ∈ S → x = z :=
    fun _ _ hx h0 ↦ by_contra fun hxz ↦ hx ⟨h0, hxz⟩
  rw [o.fundamentalClassOn_eq_sum_localOrientationAlong hn hS hU hzU hUS, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [localEval_eq o V c g (hU z) (hzU z)
    fun x hx hgx ↦ hUS z x hx (by_contra fun hxS ↦ hgx (hgA hxS))]
  exact singularKronecker_localOrientationAlong o V c g hgA _ _ _

/-- **The evaluation on `g_*[N]` is the sum of the local evaluations.** Let `N` be a compact
manifold of dimension `n` with orientation `o`, `g : N → X` continuous and `c ∈ Hⁿ(X, A; V)` a
relative class. If `g⁻¹(X ∖ A)` is finite, then the image of `c` in `Hⁿ(X; V)`, evaluated on
`g_*[N]`, is the sum over `z ∈ g⁻¹(X ∖ A)` of the local evaluations of `c` along `g` at `z`. -/
theorem evalFundamentalClass_singularCohomologyπ_eq_sum_localEval [CompactSpace N]
    (hn : finrank ℝ E = n) (hZ : (g ⁻¹' Aᶜ).Finite) :
    o.evalFundamentalClass hn V g
        ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n c) =
      ∑ z ∈ hZ.toFinset, o.localEval V c g z := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let P := TopPair.ofSubset ((g ⁻¹' Aᶜ)ᶜ : Set (TopCat.of N))
  have hgA : MapsTo (TopCat.ofHom g) ((g ⁻¹' Aᶜ)ᶜ : Set (TopCat.of N)) (A : Set (TopCat.of X)) :=
    fun _ hx ↦ of_not_not hx
  let α := TopPair.singularCohomologyMap (TopPair.ofSubsetMap _ hgA) n c
  -- The Kronecker pairing with `[N]` is the relative pairing with the image of `[N]` in
  -- `Hₙ(N, N ∖ g⁻¹(X ∖ A))`, which is the fundamental class along `g⁻¹(X ∖ A)`.
  have h₂ : ((TopCat.of N).singularKronecker ℤ n (P.singularCohomologyπ R ℤ V n α)).hom
        (o.fundamentalClass hn) =
      (P.singularKronecker ℤ n α).hom (o.fundamentalClassOn hn hZ.isCompact) :=
    (TopPair.singularKronecker_singularCohomologyπ_apply P ℤ n α _).trans (congrArg _
      (o.singularHomologyπ_fundamentalClass hn hZ.isCompact))
  -- Pulled back along `g`, the image of `c` is the image of the relative class `g^* c` of
  -- `(N, N ∖ g⁻¹(X ∖ A))`; pair it with `[N]` through `h₂`.
  rw [← evalFundamentalClass_id_singularCohomologyMap_singularCohomologyπ,
    ← TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap _ hgA,
    o.evalFundamentalClass_apply hn V (ContinuousMap.id N) (P.singularCohomologyπ R ℤ V n α),
    mapFundamentalClass_id, h₂]
  exact o.singularKronecker_fundamentalClassOn_eq_sum_localEval V c g hn hZ hgA

/-- **A class supported at one point is evaluated there.** For a compact oriented `n`-manifold `N`,
a point `z` and a class `c ∈ Hⁿ(N, N ∖ {z}; V)`, the image of `c` in `Hⁿ(N; V)`, evaluated on the
fundamental class `[N]`, is the local evaluation of `c` at `z`. -/
theorem evalFundamentalClass_id_singularCohomologyπ_compl_singleton [CompactSpace N]
    (hn : finrank ℝ E = n) (z : N)
    (c : (TopPair.ofSubset (X := TopCat.of N) ({z}ᶜ : Set N)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) :
    o.evalFundamentalClass hn V (ContinuousMap.id N)
        ((TopPair.ofSubset (X := TopCat.of N) ({z}ᶜ : Set N)).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n c) =
      o.localEval V c (ContinuousMap.id N) z := by
  have hZ : (ContinuousMap.id N ⁻¹' ({z}ᶜ : Set N)ᶜ).Finite := by simp
  rw [o.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval V c _ hn hZ]
  simp

end HomologicalOrientation

end TauCeti
