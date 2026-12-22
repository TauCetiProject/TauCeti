/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological

/-!
# Slant products evaluated on fundamental classes

Let `K` and `N` be compact oriented manifolds of dimensions `p` and `q`, and `f : K → X`,
`g : N → Y` continuous maps. For a class `φ ∈ H^(p + q)(X × Y; M)` the slant product
`φ / f_*[K] ∈ H^q(Y; M)` (`TopCat.singularSlant`) evaluated on `g_*[N]` is the evaluation of `φ`
on the image of the fundamental class of `K × N`, for the product orientation, `K` first:

`⟨φ / f_*[K], g_*[N]⟩ = ⟨φ, (f × g)_*[K × N]⟩`

(`TauCeti.HomologicalOrientation.singularKronecker_singularSlant_map_intFundamentalClass`). This
is the evaluation law of the slant product, `⟨φ / x, y⟩ = ⟨φ, x × y⟩`
(`TopCat.singularKronecker_singularSlant`), together with the product formula
`[K × N] = [K] × [N]` for fundamental classes
(`TauCeti.HomologicalOrientation.map_prodMap_intFundamentalClass_prod`). It turns the slant classes
of a class on `X` times a parameter space `Y` by classes carried by maps, such as points and loops,
into evaluations on closed oriented manifolds mapping to `X × Y`, where they can be computed by
counting zeros of sections.

The homology classes `f_*[K]` and `g_*[N]` are taken with integral chain coefficients, the unit `ℤ`
of `ModuleCat ℤ` (`TauCeti.HomologicalOrientation.intFundamentalClass`), and are multiplied into
the coefficients `ULift ℤ` of `TauCeti.HomologicalOrientation.evalFundamentalClass` by
`ℤ ⊗ ℤ ≅ ℤ ≅ ULift ℤ`. Slant products are stated over an arbitrary commutative ring and so, for
`ℤ`, are taken with the `ℤ`-linear structure `ModuleCat.instLinear` of a category of modules,
while `TauCeti.HomologicalOrientation.evalFundamentalClass` pairs classes for the structure
`Linear.preadditiveIntLinear` of a preadditive category; the class `φ` is carried from the latter
to the former by `eqToHom` along the uniqueness of the `ℤ`-linear structure, as in
`TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Slant`.

## Main results

* `TauCeti.HomologicalOrientation.singularKronecker_singularSlant_map_intFundamentalClass`:
  `⟨φ / f_*[K], g_*[N]⟩ = ⟨φ, (f × g)_*[K × N]⟩`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6 (the slant product and its
  evaluation law).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (fundamental classes) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

namespace HomologicalOrientation

/- Slant products are stated over an arbitrary commutative ring, so for `ℤ` they carry the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules; instance search would
otherwise find the structure `Linear.preadditiveIntLinear` of a preadditive category. -/
attribute [local instance 1100] ModuleCat.instLinear

variable {K N EK EN : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [ChartedSpace EK K]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N]
  [ChartedSpace (EK × EN) (K × N)] {p q : ℕ}
  (oK : HomologicalOrientation K EK p) (oN : HomologicalOrientation N EN q)
  (hp : finrank ℝ EK = p) (hq : finrank ℝ EN = q)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (M : ModuleCat.{0} ℤ)

/-- **Slant products evaluated on fundamental classes.** Let `K` and `N` be compact oriented
manifolds of dimensions `p` and `q`, and `f : K → X`, `g : N → Y` continuous maps. For a class
`φ ∈ H^(p + q)(X × Y; M)`, the slant product `φ / f_*[K]_ℤ ∈ H^q(Y; M)` evaluated on
`g_*[N]_ℤ` is the evaluation of `φ` on the image under `f × g` of the fundamental class of
`K × N` for the product orientation, `K` first: `⟨φ / f_*[K], g_*[N]⟩ = ⟨φ, (f × g)_*[K × N]⟩`. -/
theorem singularKronecker_singularSlant_map_intFundamentalClass (f : C(K, X)) (g : C(N, Y))
    (φ : @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      Linear.preadditiveIntLinear M (TopCat.of (X × Y)) (p + q)) :
    ((TopCat.of Y).singularKronecker ℤ q
        (TopCat.singularSlant ℤ M (TopCat.of X) (TopCat.of Y)
          ((λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ uliftIntIso.inv) p q (p + q) rfl
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f)).hom (oK.intFundamentalClass hp))
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L M
              (TopCat.of X ⊗ TopCat.of Y) (p + q))
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear)) φ))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hq)) =
      (prod hp oK oN).evalFundamentalClass (by rw [finrank_prod, hp, hq]) M (f.prodMap g) φ := by
  -- The image of `f_*[K] ⊗ g_*[N]` under the cross product, read in `ULift ℤ`, is
  -- `(f × g)_*[K × N]`.
  have hcls : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).map
      ((λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ uliftIntIso.inv)).app (TopCat.of X ⊗ TopCat.of Y)).hom
      ((TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) (𝟙_ (ModuleCat.{0} ℤ))
        (𝟙_ (ModuleCat.{0} ℤ)) p q (p + q) rfl).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom f)).hom (oK.intFundamentalClass hp) ⊗ₜ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom g)).hom (oN.intFundamentalClass hq))) =
      (prod hp oK oN).mapFundamentalClass (by rw [finrank_prod, hp, hq]) (f.prodMap g) := by
    have h₁ := (map_prodMap_intFundamentalClass_prod hp hq oK oN (X := TopCat.of X)
      (Y := TopCat.of Y) f g).trans
      (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ p q (p + q) rfl _ _)
    have h₂ := (prod hp oK oN).map_uliftIntIso_mapFundamentalClass
      (by rw [finrank_prod, hp, hq]) (f.prodMap g)
    rw [Functor.map_comp, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, ← h₁]
    -- `h₂` is stated for `ModuleCat.of ℤ ℤ` and `TopCat.of (X × Y)`, which are the unit
    -- `𝟙_ (ModuleCat ℤ)` and the product `TopCat.of X ⊗ TopCat.of Y` by definition.
    exact (congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).map
      uliftIntIso.inv).app (TopCat.of (X × Y))).hom h₂.symm).trans
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).mapIso uliftIntIso).app
        (TopCat.of (X × Y))).hom_inv_id_apply _)
  rw [TopCat.singularKronecker_singularSlant, hcls, evalFundamentalClass_apply]
  exact congrArg (fun F ↦ F.hom ((prod hp oK oN).mapFundamentalClass
    (by rw [finrank_prod, hp, hq]) (f.prodMap g))) (TopCat.singularKronecker_eqToHom
    (ModuleCat.of ℤ (ULift.{0} ℤ)) M Linear.preadditiveIntLinear ModuleCat.instLinear
    (Subsingleton.elim _ _) (TopCat.of X ⊗ TopCat.of Y) (p + q) φ)

end HomologicalOrientation

end TauCeti
