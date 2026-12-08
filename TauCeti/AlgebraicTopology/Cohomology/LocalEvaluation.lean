/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Evaluating a class supported near a closed set through the points of a finite preimage

Let `N` be a compact topological `n`-manifold without boundary with an orientation `o`, let
`g : N → X` be continuous and `K ⊆ X`. A relative class `c ∈ Hⁿ(X, X ∖ K; V)` gives an absolute
class `[c] ∈ Hⁿ(X; V)`, which vanishes on `X ∖ K`; the Thom class of a tube around a submanifold,
extended to the ambient space, is of this form with `K` the core. When `g⁻¹(K)` is finite, the
evaluation `⟨[c], g_*[N]⟩` only sees `g` near the points of `g⁻¹(K)`.

At a point `z` with an open neighbourhood `U` that `g` maps into `K` only at `z`, the map `g`
restricts to a map of pairs `(U, U ∖ {z}) ⟶ (X, X ∖ K)`. The **local evaluation**
`o.localEval V c g z` (`TauCeti.HomologicalOrientation.localEval`) is the Kronecker pairing of the
pull-back of `c` along it with the local orientation `o z ∈ Hₙ(N, N ∖ {z}; ℤ)`, read in
`Hₙ(U, U ∖ {z}; ℤ)` through excision. It does not depend on `U`
(`TauCeti.HomologicalOrientation.localEval_eq`), it is `0` at points that `g` does not map into
`K` (`TauCeti.HomologicalOrientation.localEval_of_notMem`), and it is `0` by convention at points
without such a neighbourhood.

The evaluation is the sum of the local evaluations
(`TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`):

`⟨[c], g_*[N]⟩ = ∑_{z ∈ g⁻¹(K)} o.localEval V c g z`.

The proof pulls `c` back along `g : (N, N ∖ g⁻¹(K)) ⟶ (X, X ∖ K)`, pairs it with the fundamental
class of `N` along the finite set `g⁻¹(K)`, which is the image of `[N]`
(`TauCeti.HomologicalOrientation.singularHomologyπ_fundamentalClass`), and splits that class as the
sum of the local orientations at the points of `g⁻¹(K)`
(`TauCeti.HomologicalOrientation.fundamentalClassOn_eq_sum_localOrientationAlong`).

The same argument, for the Thom class of an oriented vector bundle `E` of rank `n` over `N`, the
zero section and a section with finitely many zeros, computes the Euler number as the sum of the
local indices of the section
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`). For `c`
the class of `(X, X ∖ f(B))` given by the Thom class of a tube around `f : B → X`, the local
evaluations are local intersection numbers of `g` with `f`
(`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval` in
`TauCeti.Topology.VectorBundle.Thom.TubeIntersection`).

## Main definitions

* `TauCeti.HomologicalOrientation.localEval`: the local evaluation of a relative class along a map
  at a point.

## Main results

* `TauCeti.HomologicalOrientation.localEval_eq`: the local evaluation in any isolating open
  neighbourhood.
* `TauCeti.HomologicalOrientation.localEval_of_notMem`: the local evaluation vanishes at points
  that `g` does not map into `K`.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`: the
  evaluation on `g_*[N]` is the sum of the local evaluations over the finite set `g⁻¹(K)`.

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

open CategoryTheory Module Set

/-- A map `g` sending an open set `U` into `K` only at `z` restricts to a map of pairs
`(U, U ∖ {z}) ⟶ (X, X ∖ K)`. -/
theorem ContinuousMap.mapsTo_restrict_compl_singleton {N X : Type} [TopologicalSpace N]
    [TopologicalSpace X] (g : C(N, X)) {K : Set X} {z : N} {U : Set N} (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∈ K → x = z) :
    MapsTo (TopCat.ofHom (g.restrict U)) ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))
      (Kᶜ : Set (TopCat.of X)) :=
  fun x hx hgx ↦ hx (Subtype.ext (hUz x.val x.property hgx))

namespace TauCeti

namespace HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E N] {n : ℕ} (o : HomologicalOrientation N E n)
  {X : Type} [TopologicalSpace X] {K : Set X} (V : ModuleCat.{0} ℤ)
  (c : (TopPair.ofSubset (Kᶜ : Set (TopCat.of X))).singularCohomology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) (g : C(N, X))

/-- The pairing defining the local evaluation of `c` along `g` at `z`, in an open neighbourhood `U`
of `z` that `g` maps into `K` only at `z`. -/
private def evalOn {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∈ K → x = z) : V :=
  ((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ n
    (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap _ (g.mapsTo_restrict_compl_singleton hz hUz)) n c)).hom
    ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
      hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv (o z).val)

/-- The pairing along a neighbourhood does not change when the neighbourhood shrinks. -/
private theorem evalOn_of_subset {z : N} {U U' : Set N} (hU : IsOpen U) (hU' : IsOpen U')
    (hz : z ∈ U') (hU'U : U' ⊆ U) (hUz : ∀ x ∈ U, g x ∈ K → x = z) :
    evalOn o V c g hU' hz (fun x hx ↦ hUz x (hU'U hx)) = evalOn o V c g hU (hU'U hz) hUz := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let i : C(U', U) := ⟨inclusion hU'U, continuous_inclusion hU'U⟩
  have hi : i ⁻¹' {⟨z, hU'U hz⟩} ⊆ {⟨z, hz⟩} :=
    fun y hy ↦ Subtype.ext (congrArg Subtype.val hy :)
  have hj : Topology.IsOpenEmbedding (inclusion hU'U) :=
    (hU.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hU'.isOpenEmbedding_subtypeVal
  -- The excision isomorphisms of `U'` and `U` are compatible with the inclusion `U' ⊆ U`.
  have hexc : localHomologyMap R i hi n
      ((localHomologyIsoOfIsOpenEmbedding R hU'.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv
        (o z).val) =
      (localHomologyIsoOfIsOpenEmbedding R hU.isOpenEmbedding_subtypeVal ⟨z, hU'U hz⟩ n).inv
        (o z).val := by
    rw [← localHomologyIsoOfIsOpenEmbedding_trans R hj hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩,
      Iso.trans_inv, ConcreteCategory.comp_apply]
    exact localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_apply R hj ⟨z, hz⟩ hi n _
  simp only [evalOn]
  rw [← hexc, localHomologyMap_def]
  conv_rhs => rw [← ModuleCat.comp_apply, ← TopPair.singularKronecker_naturality,
    ← TopPair.singularCohomologyMap_comp_apply]
  rw [TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
    (g.mapsTo_restrict_compl_singleton hz fun x hx ↦ hUz x (hU'U hx)) rfl]

/-- The local orientation at `z ∈ g⁻¹(K)`, read through excision in an open neighbourhood `U` of `z`
and pushed into `Hₙ(N, N ∖ g⁻¹(K))`, paired with the pull-back of `c` along
`g : (N, N ∖ g⁻¹(K)) ⟶ (X, X ∖ K)`, is the pairing defining the local evaluation at `z`. -/
private theorem singularKronecker_localOrientationAlong
    (hgK : MapsTo (TopCat.ofHom g) ((g ⁻¹' K)ᶜ : Set (TopCat.of N)) (Kᶜ : Set (TopCat.of X)))
    {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U) (hUz : ∀ x ∈ U, g x ∈ K → x = z) :
    ((TopPair.ofSubset ((g ⁻¹' K)ᶜ : Set (TopCat.of N))).singularKronecker ℤ n
      (TopPair.singularCohomologyMap (TopPair.ofSubsetMap _ hgK) n c)).hom
        (o.localOrientationAlong hU hz hUz) =
      evalOn o V c g hU hz hUz := by
  rw [localOrientationAlong_def, localHomologyMap_def (ModuleCat.of ℤ (ULift.{0} ℤ))
    ⟨Subtype.val, continuous_subtypeVal⟩ (S := {(⟨z, hz⟩ : U)}) (T := g ⁻¹' K)
    (fun x (hx : x.val ∈ g ⁻¹' K) ↦ Subtype.ext (hUz x.val x.property hx)),
    ← ModuleCat.comp_apply, ← TopPair.singularKronecker_naturality,
    ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
      (g.mapsTo_restrict_compl_singleton hz hUz) rfl, evalOn]

open Classical in
/-- **The local evaluation of a relative class along a map.** Let `c ∈ Hⁿ(X, X ∖ K; V)` and
`g : N → X` for an oriented `n`-manifold `N`. If `z` has an open neighbourhood `U` that `g` maps
into `K` only at `z`, then `g` restricts to a map of pairs `(U, U ∖ {z}) ⟶ (X, X ∖ K)`, and the
local evaluation of `c` along `g` at `z` is the Kronecker pairing of the pull-back of `c` along it
with the local orientation `o z ∈ Hₙ(N, N ∖ {z}; ℤ)`, read in `Hₙ(U, U ∖ {z}; ℤ)` through excision.
It does not depend on `U` (`TauCeti.HomologicalOrientation.localEval_eq`). At a point without such
a neighbourhood it is `0` by convention. -/
def localEval (z : N) : V :=
  if h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∈ K → x = z then
    evalOn o V c g h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2
  else 0

/-- At a point without an open neighbourhood that `g` maps into `K` only at that point, the local
evaluation is `0`. -/
theorem localEval_of_not_isolated {z : N}
    (h : ¬ ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∈ K → x = z) : o.localEval V c g z = 0 :=
  dite_eq_right h

/-- **The local evaluation along any isolating neighbourhood.** For an open neighbourhood `U` of `z`
that `g` maps into `K` only at `z`, the local evaluation of `c` along `g` at `z` is the Kronecker
pairing of the pull-back of `c` along `g : (U, U ∖ {z}) ⟶ (X, X ∖ K)` with the local orientation
`o z`, read in `Hₙ(U, U ∖ {z}; ℤ)` through excision. -/
theorem localEval_eq {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUz : ∀ x ∈ U, g x ∈ K → x = z) :
    o.localEval V c g z =
      ((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ n
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap _ (g.mapsTo_restrict_compl_singleton hz hUz)) n c)).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv (o z).val) := by
  have h : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∈ K → x = z := ⟨U, hU, hz, hUz⟩
  obtain ⟨hU₀, hz₀, hU₀z⟩ := h.choose_spec
  rw [localEval, dite_eq_left h, ← evalOn_of_subset o V c g hU₀ (hU₀.inter hU) ⟨hz₀, hz⟩
    inter_subset_left hU₀z, evalOn_of_subset o V c g hU (hU₀.inter hU) ⟨hz₀, hz⟩
    inter_subset_right hUz, evalOn]

/-- **The local evaluation vanishes off the preimage**: at a point that `g` does not map into `K`,
the local evaluation is `0`. -/
theorem localEval_of_notMem {z : N} (hz : g z ∉ K) : o.localEval V c g z = 0 := by
  by_cases hU : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, g x ∈ K → x = z
  · obtain ⟨U, hU, hzU, hUz⟩ := hU
    -- No point of `U` is mapped into `K`, so `g` is a map of pairs `(U, U) ⟶ (X, X ∖ K)`, and the
    -- local orientation is paired through `Hₙ(U, U) = 0`.
    have h₀ : MapsTo (TopCat.ofHom (g.restrict U))
        ((∅ : Set U)ᶜ : Set (TopCat.of U)) (Kᶜ : Set (TopCat.of X)) :=
      fun x _ hx ↦ hz (hUz x.val x.property hx ▸ hx)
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

/-- **The evaluation on `g_*[N]` is the sum of the local evaluations.** Let `N` be a compact
manifold of dimension `n` with orientation `o`, `g : N → X` continuous and `c ∈ Hⁿ(X, X ∖ K; V)` a
relative class. If `g⁻¹(K)` is finite, then the image of `c` in `Hⁿ(X; V)`, evaluated on `g_*[N]`,
is the sum over `z ∈ g⁻¹(K)` of the local evaluations of `c` along `g` at `z`. -/
theorem evalFundamentalClass_singularCohomologyπ_eq_sum_localEval [CompactSpace N]
    (hn : finrank ℝ E = n) (hZ : (g ⁻¹' K).Finite) :
    o.evalFundamentalClass hn V g
        ((TopPair.ofSubset (Kᶜ : Set (TopCat.of X))).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n c) =
      ∑ z ∈ hZ.toFinset, o.localEval V c g z := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let P := TopPair.ofSubset ((g ⁻¹' K)ᶜ : Set (TopCat.of N))
  have hgK : MapsTo (TopCat.ofHom g) ((g ⁻¹' K)ᶜ : Set (TopCat.of N)) (Kᶜ : Set (TopCat.of X)) :=
    fun _ hx ↦ hx
  let α := TopPair.singularCohomologyMap (TopPair.ofSubsetMap _ hgK) n c
  -- Pulled back along `g`, the image of `c` is the image of the relative class `g^* c` of
  -- `(N, N ∖ g⁻¹(K))`.
  have hπ := TopPair.singularCohomologyπ_naturality (R := R) (k := ℤ) (M := V)
    (TopPair.ofSubsetMap _ hgK) n
  rw [TopPair.ofSubsetMap_fst] at hπ
  have h₁ : TopCat.singularCohomologyMap (TopCat.ofHom g) n
      ((TopPair.ofSubset (Kᶜ : Set (TopCat.of X))).singularCohomologyπ R ℤ V n c) =
      P.singularCohomologyπ R ℤ V n α :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom hπ c).trans (ConcreteCategory.comp_apply _ _ _))
  -- The Kronecker pairing with `[N]` is the relative pairing with the image of `[N]` in
  -- `Hₙ(N, N ∖ g⁻¹(K))`, which is the fundamental class along `g⁻¹(K)`.
  have h₂ : ((TopCat.of N).singularKronecker ℤ n (P.singularCohomologyπ R ℤ V n α)).hom
        (o.fundamentalClass hn) =
      (P.singularKronecker ℤ n α).hom (o.fundamentalClassOn hn hZ.isCompact) :=
    (TopPair.singularKronecker_singularCohomologyπ_apply P ℤ n α _).trans (congrArg _
      (o.singularHomologyπ_fundamentalClass hn hZ.isCompact))
  -- Term mode: the image of `c` lies in the cohomology of the ambient space of `(X, X ∖ K)`, which
  -- is `TopCat.of X` only after unfolding, so `rw` cannot match the pairing lemmas.
  refine (o.evalFundamentalClass_id_singularCohomologyMap hn V g _).symm.trans <|
    (congrArg (o.evalFundamentalClass hn V (ContinuousMap.id N)) h₁).trans <|
      (o.evalFundamentalClass_apply hn V _ _).trans <|
        (congrArg (fun x ↦ ((TopCat.of N).singularKronecker ℤ n
          (P.singularCohomologyπ R ℤ V n α)).hom x) (o.mapFundamentalClass_id hn)).trans <|
          h₂.trans ?_
  -- Each point `z` of `g⁻¹(K)` is the only one in its open neighbourhood `(g⁻¹(K) ∖ {z})ᶜ`, and
  -- the fundamental class along `g⁻¹(K)` is the sum of the local orientations at its points, read
  -- in these neighbourhoods.
  have hU : ∀ z, IsOpen (g ⁻¹' K \ {z})ᶜ := fun _ ↦ hZ.sdiff.isClosed.isOpen_compl
  have hzU : ∀ z, z ∈ (g ⁻¹' K \ {z})ᶜ := fun _ h ↦ h.2 rfl
  have hUz : ∀ z, ∀ x ∈ (g ⁻¹' K \ {z})ᶜ, g x ∈ K → x = z :=
    fun _ _ hx h0 ↦ by_contra fun hxz ↦ hx ⟨h0, hxz⟩
  rw [o.fundamentalClassOn_eq_sum_localOrientationAlong hn hZ hU hzU hUz, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [localEval_eq o V c g (hU z) (hzU z) (hUz z)]
  exact singularKronecker_localOrientationAlong o V c g hgK _ _ _

end HomologicalOrientation

end TauCeti
