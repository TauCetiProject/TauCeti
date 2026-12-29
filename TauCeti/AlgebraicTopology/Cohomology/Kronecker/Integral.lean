/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift

/-!
# Values of cohomology classes on integral homology classes

A class `a ∈ Hⁿ(X; k)` with coefficients in a commutative ring `k` takes values in `k` on the
classes of `Hₙ(X; ℤ)`. The Kronecker map `TopCat.singularKronecker` evaluates
cohomology over `k` on homology over the same ring; this file evaluates on integral homology, by
first reading `a` on integral chains (`TopCat.restrictScalarsCohomologyMap`). On the image of an
integral class the value is the Kronecker number of that class, cast to `k`. This is how rational
classes, such as the first Chern class of an orbifold line bundle, are paired with integral cycles.

For `k = ℤ/2` and homology with coefficients in `ℤ` rather than `ULift ℤ`, the evaluation through
the reduction of homology modulo two is `TopCat.modTwoKronecker`.

## Main definitions and results

* `TopCat.restrictScalarsHomologyMap_comp_map_singularKronecker`: the Kronecker map commutes with
  a change of the coefficient ring.
* `TopCat.integralKronecker`: the value of a class of `Hⁿ(X; k)` on a class of `Hₙ(X; ℤ)`, linear
  over `k` in the class.
* `TopCat.integralKronecker_singularCohomologyRingCoefficientMap`: its value on the image in
  `Hⁿ(X; k)` of an integral class.
* `TopCat.integralKronecker_naturality`: `⟨f^* a, z⟩ = ⟨a, f_* z⟩`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the universal coefficient theorem) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology HomologicalComplex TauCeti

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

variable (X : TopCat.{0}) (k : Type) [CommRing k]

/-- `TopCat.integralKronecker`, with values in the restriction of scalars of `k`. -/
private def integralKroneckerAux (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n →+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X
        →ₗ[ℤ] (ModuleCat.restrictScalars (Int.castRingHom k)).obj (𝟙_ (ModuleCat.{0} k))) :=
  letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  ModuleCat.homAddEquiv.toAddMonoidHom.comp <| (X.singularKronecker ℤ n).toAddMonoidHom.comp
    (X.restrictScalarsCohomologyMap (Int.castRingHom k)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n).hom.toAddMonoidHom

/-- `TopCat.integralKroneckerAux` is `k`-linear in the class: over `k` it is the Kronecker map on
the image of the integral class in `Hₙ(X; k)`. -/
private theorem integralKroneckerAux_smul (n : ℕ) (r : k)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    (X.integralKroneckerAux k n (r • a) z : k) = r • (X.integralKroneckerAux k n a z : k) := by
  have key (b : X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n) :
      (X.integralKroneckerAux k n b z : k) = (X.singularKronecker k n b).hom
        (X.restrictScalarsHomologyMap (Int.castRingHom k)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n z) :=
    congr($(X.restrictScalarsHomologyMap_comp_map_singularKronecker (Int.castRingHom k)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n b).hom z).symm
  rw [key, key, map_smul]
  -- The action of `k` on morphisms of `k`-modules is pointwise (`ModuleCat.hom_smul`). The point is
  -- an element of the restriction of scalars of `Hₙ(X; k)`, so `rw` cannot apply it.
  exact LinearMap.smul_apply r (X.singularKronecker k n a).hom _

/-- **The values of a cohomology class on integral homology classes.** A class `a ∈ Hⁿ(X; k)` with
coefficients in a commutative ring `k` has a value `⟨a, z⟩ ∈ k` on every class `z ∈ Hₙ(X; ℤ)`,
`k`-linear in `a` and additive in `z`. -/
def integralKronecker (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n →ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X →+
        k) where
  toFun a := (X.integralKroneckerAux k n a).toAddMonoidHom
  map_add' a b := by ext z; exact congr($(map_add (X.integralKroneckerAux k n) a b) z)
  map_smul' r a := by ext z; exact X.integralKroneckerAux_smul k n r a z

/-- The value of `a` on an integral class is the Kronecker number of `a` read on integral chains. -/
theorem integralKronecker_apply (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    X.integralKronecker k n a z =
      (X.singularKronecker ℤ n (X.restrictScalarsCohomologyMap (Int.castRingHom k)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n a)).hom z :=
  (rfl)

/-- **The value of an integral class is its Kronecker number.** If `a ∈ Hⁿ(X; ℤ)` and
`z ∈ Hₙ(X; ℤ)`, the value on `z` of the image of `a` in `Hⁿ(X; k)` is the integer `⟨a, z⟩`, cast to
`k`. -/
@[simp]
theorem integralKronecker_singularCohomologyRingCoefficientMap (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    X.integralKronecker k n (X.singularCohomologyRingCoefficientMap (Int.castRingHom k) n
      (X.uliftIntegralCohomologyEquiv n a)) z = (((X.singularKronecker ℤ n a).hom z).down : k) := by
  rw [← X.singularKronecker_uliftIntegralCohomologyEquiv n a z]
  set b := X.uliftIntegralCohomologyEquiv n a
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have h1 := X.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap
    (Int.castRingHom k) n b
  have h2 := X.singularKronecker_singularCohomologyChainCoefficientMap ℤ
    (ModuleCat.ofHom (ULift.moduleEquiv.{0, 0} (R := ℤ) (M := ℤ)).toLinearMap) n
    (X.singularCohomologyValueMap ℤ (ModuleCat.unitToRestrictScalars (Int.castRingHom k)) n b)
  have h3 := X.singularKronecker_coefficient_naturality ℤ
    (ModuleCat.unitToRestrictScalars (Int.castRingHom k)) n b
  have h4 := (congrArg (X.singularKronecker ℤ n) h1).trans
    (h2.trans (congrArg (((singularHomologyFunctor (ModuleCat ℤ) n).map (ModuleCat.ofHom
      (ULift.moduleEquiv.{0, 0} (R := ℤ) (M := ℤ)).toLinearMap)).app X ≫ ·) h3))
  have h5 : uliftIntIso.hom =
      ModuleCat.ofHom (ULift.moduleEquiv.{0, 0} (R := ℤ) (M := ℤ)).toLinearMap := by
    ext n
    exact uliftIntIso_hom_apply n
  rw [uliftIntHomologyIso_hom, h5]
  exact (congrArg (fun φ ↦ φ.hom z) h4).trans
    (ModuleCat.unitToRestrictScalars_apply (Int.castRingHom k) _)

/-- **Naturality.** The value of `f^* a` on `z` is the value of `a` on `f_* z`. -/
theorem integralKronecker_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    X.integralKronecker k n (TopCat.singularCohomologyMap f n a) z =
      Y.integralKronecker k n a ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map f).hom z) := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have h1 := ConcreteCategory.congr_hom (restrictScalarsCohomologyMap_naturality
    (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) f n) a
  have h2 := singularKronecker_naturality f ℤ n (Y.restrictScalarsCohomologyMap (Int.castRingHom k)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n a)
  exact congrArg (fun φ ↦ φ.hom z) ((congrArg (X.singularKronecker ℤ n) h1).trans h2)

end TopCat
