/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Excision

/-!
# Relative cup products of excisive couples with values in local systems

Let `U` and `V` be subsets of a space `X`, `L`, `K` and `N` local systems of modules over a
commutative ring `R` on `X`, and `μ : L ⊗ K ⟶ N` a pairing. The cup product
(`TauCeti.LocalCoefficientSystem.cupCochain`) of a cochain vanishing on the singular simplices of
`U` with a cochain vanishing on those of `V` vanishes on every simplex lying in `U` or in `V`: such
a simplex has its front face in `U` or its back face in `V`. It need not vanish on the simplices of
`U ∪ V` meeting both sets outside their intersection, so it is not a relative cochain of
`(X, U ∪ V)`.

It is, however, a cochain vanishing on the simplices of `U` and on those of `V`
(`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`). The couple `U`, `V` is *excisive*
for `N` when the inclusion of the relative cochains of `(X, U ∪ V)` into these cochains
(`TauCeti.LocalCoefficientSystem.directCochainComplexToSmallRelative`) is a quasi-isomorphism. This
holds when `U` and `V` are open in `U ∪ V`
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative'`), and for the
preimages under a Serre fibration of two subcomplexes of a relative CW complex
(`TauCeti.TopCat.quasiIso_directCochainComplexToSmallRelative_preimage_sup`).

**The relative cup product.** For an excisive couple, composing the cup product of cochains with the
inverse of the comparison on cohomology gives

`Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)`

for `p + q = n` (`TauCeti.LocalCoefficientSystem.directRelativeCup`), characterized by its image
under the comparison (`TauCeti.LocalCoefficientSystem.homologyMap_directRelativeCup`). Under
`Hⁿ(X, U ∪ V; N) ⟶ Hⁿ(X; N)` it is the cup product of the images of the two classes
(`TauCeti.LocalCoefficientSystem.directCohomologyπ_directRelativeCup`). Hence, when `U` and `V`
cover `X`, classes restricting to zero on `U` and on `V` have zero cup product
(`TauCeti.LocalCoefficientSystem.cup_eq_zero_of_union_eq_univ_of_quasiIso`), the relative
cohomology of `(X, X)` being zero.

These are the local-coefficient forms of the constant-coefficient relative cup product of an
excisive couple (`TopCat.singularRelativeCup`) and its consequences. Relative cohomology with
values in a local system, such as the cohomology of a base pair with values in the local system of
fibre cohomology of a fibration, pairs through them along the unions of subspaces of a filtration.

## Main definitions

* `TauCeti.LocalCoefficientSystem.directRelativeCup`: the relative cup product
  `Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)`.

## Main results

* `TauCeti.LocalCoefficientSystem.directCohomologyπ_directRelativeCup`: the relative cup product
  in absolute cohomology.
* `TauCeti.LocalCoefficientSystem.cup_eq_zero_of_union_eq_univ_of_quasiIso`: classes vanishing on
  the two sets of an excisive cover have zero cup product, in particular on those of an open cover
  (`TauCeti.LocalCoefficientSystem.cup_eq_zero_of_union_eq_univ`).

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2 (the relative cup product
  `Hᵖ(X, A) × H^q(X, B) ⟶ H^(p+q)(X, A ∪ B)` for open `A` and `B`, through the cochains vanishing
  on the chains of `A` and of `B`) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe v w

namespace TauCeti.LocalCoefficientSystem

section Cup

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}}
  {L K N : LocalCoefficientSystem.{max v w, v, max v w} R X} (μ : L ⊗ K ⟶ N) (U V : Set X)

/-- The cup product of a cochain vanishing on the simplices of `U` with a cochain vanishing on those
of `V` vanishes on the simplices of `U` and on those of `V`. -/
private lemma cupCochain_mem_range_smallRelativeCochainComplexι (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    cupCochain μ p q n h ((((TopPair.ofSubset U).directCochainComplexι L).f p).hom a)
        ((((TopPair.ofSubset V).directCochainComplexι K).f q).hom b) ∈
      LinearMap.range ((smallRelativeCochainComplexι N U V).f n).hom := by
  -- The subspace of `(X, U)` is included by `ContinuousMap.subtypeVal U`, by definition, and
  -- likewise for `V`.
  have ha : (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f p
      ((((TopPair.ofSubset U).directCochainComplexι L).f p).hom a) = 0 :=
    ((TopPair.ofSubset U).exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback L p
      _).1 ⟨a, rfl⟩
  have hb : (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) K).f q
      ((((TopPair.ofSubset V).directCochainComplexι K).f q).hom b) = 0 :=
    ((TopPair.ofSubset V).exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback K q
      _).1 ⟨b, rfl⟩
  refine (exists_smallRelativeCochainComplexι_f_apply_eq_iff N U V n _).2 ⟨?_, ?_⟩
  · rw [cochainComplexPullback_f_cupCochain, ha, map_zero, LinearMap.zero_apply]
  · rw [cochainComplexPullback_f_cupCochain, hb, map_zero]

/-- **The cup product of a cochain vanishing on `U` with a cochain vanishing on `V`**, as a cochain
vanishing on the simplices of `U` and of `V`: `C^p(X, U; L) × C^q(X, V; K) ⟶ C^n_{U,V}(X; N)` for
`p + q = n`, through `μ : L ⊗ K ⟶ N`. In the cochains of `X` it is the cup product
(`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexι_f_directRelativeCupCochain`). -/
def directRelativeCupCochain (p q n : ℕ) (h : p + q = n) :
    ((TopPair.ofSubset U).directCochainComplex L).X p →ₗ[R]
      ((TopPair.ofSubset V).directCochainComplex K).X q →ₗ[R]
        (smallRelativeCochainComplex N U V).X n :=
  LinearMap.codRestrict₂
    ((cupCochain μ p q n h).compl₁₂ (((TopPair.ofSubset U).directCochainComplexι L).f p).hom
      (((TopPair.ofSubset V).directCochainComplexι K).f q).hom)
    ((smallRelativeCochainComplexι N U V).f n).hom
    (smallRelativeCochainComplexι_f_injective N U V n)
    (cupCochain_mem_range_smallRelativeCochainComplexι μ U V p q n h)

/-- In the cochains of `X`, the cup product of a cochain vanishing on `U` with a cochain vanishing
on `V` is the cup product. -/
@[simp]
lemma smallRelativeCochainComplexι_f_directRelativeCupCochain (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplexι N U V).f n).hom (directRelativeCupCochain μ U V p q n h a b) =
      cupCochain μ p q n h ((((TopPair.ofSubset U).directCochainComplexι L).f p).hom a)
        ((((TopPair.ofSubset V).directCochainComplexι K).f q).hom b) :=
  LinearMap.codRestrict₂_apply _ _ _ _ a b

/-- **The Leibniz rule for the cup product of a cochain vanishing on `U` with a cochain vanishing on
`V`**: `δ(a ⌣ b) = δa ⌣ b + (-1)^p a ⌣ δb` for `a` of degree `p`. -/
theorem d_directRelativeCupCochain (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplex N U V).d n (n + 1)).hom
        (directRelativeCupCochain μ U V p q n h a b) =
      directRelativeCupCochain μ U V (p + 1) q (n + 1)
          ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((((TopPair.ofSubset U).directCochainComplex L).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • directRelativeCupCochain μ U V p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((((TopPair.ofSubset V).directCochainComplex K).d q (q + 1)).hom b) := by
  refine smallRelativeCochainComplexι_f_injective N U V (n + 1) ?_
  -- The inclusions commute with the differentials; then use the absolute Leibniz rule.
  simp only [map_add, map_zsmul, smallRelativeCochainComplexι_f_directRelativeCupCochain,
    ← Hom.comm_apply, d_cupCochain]

variable {U V}

/-- **The relative cup product of an excisive couple** with values in local systems,
`Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)` for `p + q = n`, through a pairing
`μ : L ⊗ K ⟶ N`. Here `U` and `V` are excisive for `N` when the inclusion of the relative cochains
of `(X, U ∪ V)` into the cochains vanishing on the simplices of `U` and of `V` is a
quasi-isomorphism (`hUV`), for instance when `U` and `V` are open in `U ∪ V`
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative'`). The product is the
cup product of representing cocycles, which vanishes on the simplices of `U` and of `V`, followed by
the inverse of that comparison on cohomology. -/
def directRelativeCup
    (hUV : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V)) (p q n : ℕ)
    (h : p + q = n) :
    (TopPair.ofSubset U).directCohomology L p →ₗ[R]
      (TopPair.ofSubset V).directCohomology K q →ₗ[R]
        (TopPair.ofSubset (U ∪ V)).directCohomology N n :=
  -- `hUV` is used only through instance search for `inv` below, which the unused-variables linter
  -- does not see; naming it here keeps the explicit binder.
  have := hUV
  (TauCeti.CochainComplex.moduleCatHomologyMap₂ (directRelativeCupCochain μ U V)
    (d_directRelativeCupCochain μ U V) p q n h).compr₂
      (inv (homologyMap (directCochainComplexToSmallRelative.{max v w, v, w} N U V) n)).hom

/-- The relative cup product is characterized by its image under the small-cochain comparison: the
class of the cup product of representing cocycles, as a cocycle vanishing on the simplices of `U`
and of `V`. -/
@[simp]
lemma homologyMap_directRelativeCup
    (hUV : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V)) (p q n : ℕ)
    (h : p + q = n) (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    (homologyMap (directCochainComplexToSmallRelative.{max v w, v, w} N U V) n).hom
        (directRelativeCup μ hUV p q n h x y) =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (directRelativeCupCochain μ U V)
        (d_directRelativeCupCochain μ U V) p q n h x y := by
  simp [directRelativeCup]

/-- **The relative cup product in absolute cohomology**: the image in `Hⁿ(X; N)` of the relative
cup product of `x ∈ Hᵖ(X, U; L)` and `y ∈ H^q(X, V; K)` is the cup product of the images of `x` in
`Hᵖ(X; L)` and of `y` in `H^q(X; K)`. -/
@[simp]
theorem directCohomologyπ_directRelativeCup
    (hUV : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V)) (p q n : ℕ)
    (h : p + q = n) (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    ((TopPair.ofSubset (U ∪ V)).directCohomologyπ N n).hom
        (directRelativeCup μ hUV p q n h x y) =
      cup μ p q n h (((TopPair.ofSubset U).directCohomologyπ L p).hom x)
        (((TopPair.ofSubset V).directCohomologyπ K q).hom y) := by
  -- The map to absolute cohomology factors through the small-cochain comparison.
  rw [TopPair.directCohomologyπ, ← directCochainComplexToSmallRelative_smallRelativeCochainComplexι,
    homologyMap_comp, ModuleCat.comp_apply, homologyMap_directRelativeCup,
    cup_eq_moduleCatHomologyMap₂]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (smallRelativeCochainComplexι_f_directRelativeCupCochain μ U V) p q n h x y

/-- The cup product of a class of `Hᵖ(X; L)` coming from `Hᵖ(X, U; L)` and a class of `H^q(X; K)`
coming from `H^q(X, V; K)`, for an excisive couple `U`, `V`, comes from `Hⁿ(X, U ∪ V; N)`: it is
the image of their relative cup product. -/
theorem cup_mem_range_directCohomologyπ
    (hUV : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V)) {p q n : ℕ}
    (h : p + q = n) {α : L.cohomology p} {β : K.cohomology q}
    (hα : α ∈ Set.range ((TopPair.ofSubset U).directCohomologyπ L p).hom)
    (hβ : β ∈ Set.range ((TopPair.ofSubset V).directCohomologyπ K q).hom) :
    cup μ p q n h α β ∈ Set.range ((TopPair.ofSubset (U ∪ V)).directCohomologyπ N n).hom := by
  obtain ⟨x, rfl⟩ := hα
  obtain ⟨y, rfl⟩ := hβ
  exact ⟨_, directCohomologyπ_directRelativeCup μ hUV p q n h x y⟩

/-- **Classes vanishing on the two sets of an excisive cover have zero cup product.** Let `U` and
`V` be an excisive couple of subsets with `U ∪ V = X`. If `α ∈ Hᵖ(X; L)` restricts to `0` on `U`
and `β ∈ H^q(X; K)` restricts to `0` on `V`, then `α ⌣ β = 0`: by the long exact sequences of the
pairs, `α` and `β` come from `Hᵖ(X, U; L)` and `H^q(X, V; K)`, so `α ⌣ β` comes from
`Hⁿ(X, U ∪ V; N) = Hⁿ(X, X; N)`, whose image in `Hⁿ(X; N)` is `0`. -/
theorem cup_eq_zero_of_union_eq_univ_of_quasiIso
    (hUV : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V))
    (hcov : U ∪ V = Set.univ) {p q n : ℕ} (h : p + q = n) {α : L.cohomology p}
    {β : K.cohomology q}
    (hα : (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L p).hom α = 0)
    (hβ : (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) K q).hom β = 0) :
    cup μ p q n h α β = 0 :=
  TopPair.eq_zero_of_mem_range_directCohomologyπ_ofSubset_univ hcov
    (cup_mem_range_directCohomologyπ μ hUV h
      ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
        ((TopPair.ofSubset U).directCohomology_exact_space L p) hα)
      ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
        ((TopPair.ofSubset V).directCohomology_exact_space K q) hβ))

/-- **Classes vanishing on the two sets of an open cover have zero cup product**: the case of open
sets of `TauCeti.LocalCoefficientSystem.cup_eq_zero_of_union_eq_univ_of_quasiIso`. -/
theorem cup_eq_zero_of_union_eq_univ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {p q n : ℕ} (h : p + q = n) {α : L.cohomology p} {β : K.cohomology q}
    (hα : (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L p).hom α = 0)
    (hβ : (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) K q).hom β = 0) :
    cup μ p q n h α β = 0 :=
  cup_eq_zero_of_union_eq_univ_of_quasiIso μ
    (quasiIso_directCochainComplexToSmallRelative'.{v, w, w} N (hU.preimage continuous_subtypeVal)
      (hV.preimage continuous_subtypeVal)) hUV h hα hβ

end Cup

end TauCeti.LocalCoefficientSystem
