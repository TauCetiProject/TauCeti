/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.BaseChange

/-!
# Generators of the cohomology of complex projective space under a change of coefficients

Let `f : R →+* k` be a homomorphism of commutative rings. The change of coefficients
`H²ⁱ(CPⁿ; R) → H²ⁱ(CPⁿ; k)` along `f` sends a generator of the `R`-module `H²ⁱ(CPⁿ; R)` to a
generator of the `k`-module `H²ⁱ(CPⁿ; k)`, for `i ≤ n`
(`TauCeti.ComplexProjectiveSpace.span_singularCohomologyRingCoefficientMap_eq_top`). For example,
the first Chern class of the Hopf line, which generates `H²(CPⁿ; ℤ)`, generates `H²(CPⁿ; k)` for
every commutative ring `k`.

The homology of `CPⁿ` is free, so `H²ⁱ(CPⁿ; R, M) ≅ M`, naturally in the `R`-module `M` of cochain
values. Every element of `M = k` is the image of `1` under an endomorphism `x ↦ r x` of `k`
following `f`, so every class with values in `k` is a multiple of the image of the generator.

## Main results

* `TauCeti.ComplexProjectiveSpace.exists_singularCohomologyValueMap_eq`: if `c` generates
  `H²ⁱ(CPⁿ; R)`, then every class with values in an `R`-module `M` is the image of `c` under a map
  `R ⟶ M` of cochain values.
* `TauCeti.ComplexProjectiveSpace.span_singularCohomologyRingCoefficientMap_eq_top`: change of
  coefficients along `f` carries generators of `H²ⁱ(CPⁿ; R)` to generators of `H²ⁱ(CPⁿ; k)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the universal coefficient theorem) and Section 3.A.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {R k : Type} [CommRing R] [CommRing k]

/-- If `c` generates `H²ⁱ(CPⁿ; R)`, then every class with values in an `R`-module `M` is the image
of `c` under a map `R ⟶ M` of cochain values. -/
theorem exists_singularCohomologyValueMap_eq {i : ℕ} (hi : i ≤ n)
    {c : (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat.{0} R)) R
      (𝟙_ (ModuleCat.{0} R)) (2 * i)} (hc : Submodule.span R {c} = ⊤) {M : ModuleCat.{0} R}
    (z : (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat.{0} R)) R M
      (2 * i)) :
    ∃ g : 𝟙_ (ModuleCat.{0} R) ⟶ M,
      (TopCat.of (ComplexProjectiveSpace n)).singularCohomologyValueMap R g (2 * i) c = z := by
  let e := singularCohomologyEquiv (n := n) (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R)) hi
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1
    (hc.symm ▸ Submodule.mem_top : e.symm (𝟙 _) ∈ Submodule.span R {c})
  have hs' : s • e c = 𝟙 _ := by rw [← map_smul, hs, LinearEquiv.apply_symm_apply]
  refine ⟨s • singularCohomologyEquiv (𝟙_ (ModuleCat.{0} R)) M hi z,
    (singularCohomologyEquiv (𝟙_ (ModuleCat.{0} R)) M hi).injective ?_⟩
  rw [singularCohomologyEquiv_singularCohomologyValueMap, Linear.comp_smul, ← Linear.smul_comp]
  exact (congrArg (· ≫ _) hs').trans (Category.id_comp _)

/-- **Change of coefficients carries generators to generators.** For a homomorphism `f : R →+* k`
of commutative rings and `i ≤ n`, if `c` spans the `R`-module `H²ⁱ(CPⁿ; R)`, then its image spans
the `k`-module `H²ⁱ(CPⁿ; k)`. -/
theorem span_singularCohomologyRingCoefficientMap_eq_top (f : R →+* k) {i : ℕ} (hi : i ≤ n)
    {c : (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat.{0} R)) R
      (𝟙_ (ModuleCat.{0} R)) (2 * i)} (hc : Submodule.span R {c} = ⊤) :
    Submodule.span k {((TopCat.of (ComplexProjectiveSpace n)).singularCohomologyRingCoefficientMap
      f (2 * i) c)} = ⊤ := by
  let X := TopCat.of (ComplexProjectiveSpace n)
  let G := ModuleCat.restrictScalars f
  -- The cohomology of `ULift R`-chains and of `R`-chains, with values in `k`.
  let κ := X.singularCohomologyChainCoefficientMap R (G.obj (𝟙_ (ModuleCat.{0} k)))
    (ModuleCat.ofHom (ULift.moduleEquiv.{0, 0} (R := R) (M := R)).toLinearMap) (2 * i)
  let Θ := X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) (2 * i)
  have : IsIso κ := by
    have h := (X.singularCohomologyChainCoefficientIso R (G.obj (𝟙_ (ModuleCat.{0} k)))
      (ULift.moduleEquiv.{0, 0} (R := R) (M := R)).toModuleIso (2 * i)).isIso_hom
    rwa [TopCat.singularCohomologyChainCoefficientIso_hom] at h
  rw [eq_top_iff]
  intro y _
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso κ).2 (Θ y)
  obtain ⟨g, rfl⟩ := exists_singularCohomologyValueMap_eq hi hc z
  -- The map `g : R ⟶ k` of cochain values is `f` followed by multiplication by `r = g 1`.
  let r : k := g (1 : R)
  have hg : g = ModuleCat.unitToRestrictScalars f ≫ G.map (r • 𝟙 (𝟙_ (ModuleCat.{0} k))) := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    -- Restriction of scalars is the identity on underlying maps.
    have h : G.map (r • 𝟙 (𝟙_ (ModuleCat.{0} k))) (f 1 : k) = r * f 1 := rfl
    rw [map_one, mul_one] at h
    refine h.symm.trans ?_
    rw [← map_one f, ← ModuleCat.unitToRestrictScalars_apply f 1]
    exact (ConcreteCategory.comp_apply _ _ _).symm
  refine Submodule.mem_span_singleton.2 ⟨r, (ConcreteCategory.bijective_of_isIso Θ).1 ?_⟩
  refine (X.restrictScalarsCohomologyMap_smul f _ (2 * i) r _).trans (Eq.trans ?_ hz)
  rw [TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap, hg,
    TopCat.singularCohomologyValueMap_comp]
  exact (ConcreteCategory.congr_hom
    (ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map R _
      (G.map (r • 𝟙 (𝟙_ (ModuleCat.{0} k)))) (2 * i)) _).symm

end TauCeti.ComplexProjectiveSpace
