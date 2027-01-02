/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-!
# The Kronecker map under a change of coefficient ring

Let `f : R →+* k` be a homomorphism of commutative rings, write `G` for restriction of scalars
along `f`, and let `c : T ⟶ G k` be a map from an `R`-module `T`. Homology classes with coefficients
in `T` map to homology over `k` (`TopCat.restrictScalarsHomologyMap`), and cohomology classes over
`k` restrict to cohomology over `R` (`TopCat.restrictScalarsCohomologyMap`). The Kronecker map
`TopCat.singularKronecker` is compatible with these maps: `⟨α, f_* x⟩ = ⟨f^* α, x⟩`.

## Main results

* `TopCat.restrictScalarsHomologyMap_comp_map_singularKronecker`: the Kronecker map commutes with
  a change of the coefficient ring.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the universal coefficient theorem) and Section 3.A (change of coefficients).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology HomologicalComplex

universe w

namespace TopCat

/-- **The Kronecker map under a change of coefficient ring**, `⟨α, f_* x⟩ = ⟨f^* α, x⟩`: for a class
`x ∈ Hₙ(X; T)` and `α ∈ Hⁿ(X; k)`, evaluating `α` over `k` on the comparison of `x` in `Hₙ(X; k)` is
evaluating the restricted class `f^* α ∈ Hⁿ(X; T, G k)` on `x` over `R`, where `G` is the
restriction of scalars along `f : R →+* k`. -/
theorem restrictScalarsHomologyMap_comp_map_singularKronecker (X : TopCat.{w}) {R k : Type w}
    [CommRing R] [CommRing k] (f : R →+* k) {T : ModuleCat.{w} R}
    (c : T ⟶ (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) (n : ℕ)
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    X.restrictScalarsHomologyMap f c n ≫
        (ModuleCat.restrictScalars f).map (X.singularKronecker k n α) =
      X.singularKronecker R n (X.restrictScalarsCohomologyMap f c n α) := by
  obtain ⟨φ, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ n)).1
      inferInstance α
  have hT := ConcreteCategory.congr_hom (X.map_homologyπ_restrictScalarsCohomologyMap f c n) φ
  refine Eq.trans ?_ (congrArg (X.singularKronecker R n) hT).symm
  refine (cancel_epi (((toSSet.obj X).chainComplex T).homologyπ n)).1 ?_
  have hk := X.singularKronecker_homologyπ k n φ
  have hR := X.singularKronecker_homologyπ R n
    (cyclesMap (X.restrictScalarsCochainMap f c) n
      ((((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).sc
        n).mapCyclesIso (ModuleCat.restrictScalars f)).inv φ))
  have hc : ((((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).sc n).mapCyclesIso
        (ModuleCat.restrictScalars f)).hom ≫ (ModuleCat.restrictScalars f).map
        (((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).iCycles n) =
      (((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj
        ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k)))).iCycles n :=
    ShortComplex.mapCyclesIso_hom_iCycles _ _
  -- The class maps land in `homology` of the chain complexes, while the Kronecker maps and the
  -- comparisons are stated on `singularHomologyFunctor`; the two agree only after unfolding, so
  -- `rw` cannot cross the composites and the squares are pasted as terms.
  exact (X.homologyπ_restrictScalarsHomologyMap_assoc f c n _).trans <|
    (congrArg (_ ≫ _ ≫ ·) (((ModuleCat.restrictScalars f).map_comp _ _).symm.trans <|
      (congrArg (ModuleCat.restrictScalars f).map hk).trans
        ((ModuleCat.restrictScalars f).map_comp _ _))).trans <|
    (congrArg (_ ≫ ·) ((reassoc_of% hc) _)).trans <|
    (cyclesMap_i_assoc _ n _).trans <|
    (congrArg (_ ≫ ·) (X.iCycles_cyclesMap_restrictScalarsCochainMap f c n φ).symm).trans hR.symm

end TopCat
