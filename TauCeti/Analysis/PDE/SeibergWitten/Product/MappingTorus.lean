/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.IntersectionForm
import TauCeti.LinearAlgebra.BilinearForm.HyperbolicPair

/-!
# Line labels on `(ℝ / pℤ) × Y_φ`: the self-dual part of the determinant class

For the product `(ℝ / pℤ) × Y_φ` with a surface mapping torus `Y_φ` with `b₁(Y_φ) = 1`, the pairing
against `[ℝ / pℤ] × [Y_φ]` has a hyperbolic pair spanning it modulo torsion
(`TauCeti.MappingTorus.exists_hyperbolicPair_singularCupPairing_addCircleProd`), so its scalar
extension is a nondegenerate plane with positive index one. There a nonpullback label with
`d(e) ≥ 0` has `l · h ≠ 0` for every class `h` with `h · h > 0`
(`TauCeti.SeibergWitten.baseChange_one_tmul_two_smul_sub_ne_zero_mappingTorus`), with no
nondegeneracy hypothesis: this specialises
`TauCeti.SeibergWitten.exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg` to `Y_φ`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module
open scoped TensorProduct

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SeibergWitten

section MappingTorus

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)
  [Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  [Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  {E : Type} [T2Space F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E F] [CompactSpace F] [ConnectedSpace F]
  (o : HomologicalOrientation F E 2) (hn : finrank ℝ E = 2)
  {N E' : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N]
  (o' : HomologicalOrientation N E' 3) (hn' : finrank ℝ E' = 3) (g : N ≃ₜ MappingTorus φ)

/-- **Nonpullback labels with `d(e) ≥ 0` on `(ℝ / pℤ) × Y_φ` pair nontrivially with every positive
class.** Let `φ` be an orientation-preserving homeomorphism of a closed connected oriented surface
with `det (1 - φ_*) ≠ 0` on `H₁(F; ℤ)`, so that `b₁(Y_φ) = 1`, and let `[Y_φ] = g_*[N]_ℤ` be the
fundamental class carried by a homeomorphism `g : N ≃ₜ Y_φ` from a closed oriented three-manifold.
Let `κ` be pulled back from `Y_φ`, let `e` not be pulled back from `Y_φ`, and let
`d(e) = e · e - κ · e ≥ 0` against `[ℝ / pℤ] × [Y_φ]`. Then `l = 2e - κ` has `l · h ≠ 0` for every
class `h` of `K ⊗[ℤ] H²((ℝ / pℤ) × Y_φ; ℤ)` with `h · h > 0`. Here the scalar extension of the
pairing is nondegenerate with positive index one, so the line through `h` is a maximal
positive-definite subspace. If `K = ℝ`, `[ℝ / pℤ] × [Y_φ]` is the fundamental class of the
product, and `ℝ ⊗[ℤ] H²(X; ℤ) = H²(X; ℝ)` carries `h` to the class of a self-dual harmonic form of
a metric (none of these identifications is proved here), this says that `l⁺ ≠ 0` for every
metric: the wall value `-2π l · [ω_g]` of the unperturbed equations never vanishes. -/
theorem baseChange_one_tmul_two_smul_sub_ne_zero_mappingTorus (p : ℝ) [Fact (0 < p)]
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn)
    (hdet : (LinearMap.id -
      (HomologicalComplex.homologyMap (MappingTorus.monodromyChainMap φ (ModuleCat.of ℤ ℤ))
        1).hom).det ≠ 0)
    {e κ : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 2).hom)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 2).hom)
    (hd : 0 ≤
      (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))) e e -
      (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))) κ e)
    {h : K ⊗[ℤ] (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hh : 0 < LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))))) h) :
    LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))))
      (1 ⊗ₜ ((2 : ℤ) • e - κ)) h ≠ 0 := by
  obtain ⟨v, t, hv, ht, hvt, htv, hspan⟩ :=
    MappingTorus.exists_hyperbolicPair_singularCupPairing_addCircleProd φ o hn o' hn' g p hφ hdet
  have : FiniteDimensional K (K ⊗[ℤ]
      (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :=
    Module.finite_of_finrank_eq_succ
      (LinearMap.BilinForm.finrank_tensorProduct_eq_two_of_isOfFinAddOrder_span ht hvt htv hspan)
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hh
  -- The line through `h` is a maximal positive-definite subspace, since `b₂⁺ = 1`.
  obtain ⟨h', hh', hne⟩ :=
    exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg (K := K) _ hκ he hd
    (LinearMap.BilinForm.nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_span ht hvt
      htv hspan) (QuadraticMap.posDef_restrict_span_singleton hh) (by
      rw [LinearMap.BilinForm.sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span hv
        ht hvt htv hspan, finrank_span_singleton hh0])
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh'
  exact fun h0 ↦ hne (by rw [map_smul, h0, smul_zero])

end MappingTorus

end TauCeti.SeibergWitten
