/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm

/-!
# Line labels on `(ℝ / pℤ) × N`: the self-dual part of the determinant class

Let `N` be a closed oriented three-manifold whose first integral homology `H₁(N; ℤ)` is finitely
generated, and let `X = (ℝ / pℤ) × N`. A `Spinᶜ` structure on `X` twisted by a Hermitian line `E`
has determinant class `l = 2e - κ`, where `e = c₁(E)` and `κ` is the canonical class. If `κ` is
pulled back from `N`, `e` is not, and `d(e) = e · e - κ · e ≥ 0` against `[ℝ / pℤ] × [N]_ℤ`, then
`l` pairs nontrivially with every maximal positive-definite subspace of the real intersection form
of `X` (`TauCeti.SeibergWitten.`
`exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg_intFundamentalClass`).

This specialises
`TauCeti.SeibergWitten.exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg` to
`y = [N]_ℤ` and discharges its two hypotheses on the scalar extension of the cup pairing:
`𝕜 ⊗[ℤ] H²(X; ℤ)` is finite dimensional
(`TauCeti.HomologicalOrientation.finite_tensorProduct_singularCohomology_addCircle`), and the
pairing on it is nondegenerate (`TauCeti.HomologicalOrientation.`
`nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle`),
since Poincaré duality pairs `pr₂^* H²(N; ℤ)` with `θ_p ⌣ pr₂^* H¹(N; ℤ)` perfectly modulo
torsion. With `ℝ ⊗[ℤ] H²(X; ℤ) = H²(X; ℝ)`, positive-definite subspaces read as the self-dual
harmonic forms of a metric, and `[ℝ / pℤ] × [N]_ℤ` the fundamental class of `X` (none of these
identifications is proved here), this says `l⁺ ≠ 0` for every metric: the unperturbed
Seiberg–Witten equations of such a label are off the wall, whatever `b₁(N)`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module
open scoped TensorProduct

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SeibergWitten

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p : ℝ) [Fact (0 < p)]
  {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (oN : HomologicalOrientation N F 3) (hN : finrank ℝ F = 3)
  [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of N))]

/-- **Nonpullback labels with `d(e) ≥ 0` on `(ℝ / pℤ) × N` have `l⁺ ≠ 0`**: let `N` be a closed
oriented three-manifold with finitely generated `H₁(N; ℤ)`, let `κ` be pulled back from `N`, let
`e` not be pulled back from `N`, and let `d(e) = e · e - κ · e ≥ 0` against `[ℝ / pℤ] × [N]_ℤ`.
Let `P` be a subspace of `K ⊗[ℤ] H²((ℝ / pℤ) × N; ℤ)` on which the cup pairing is positive
definite, of dimension at least its positive index of inertia. Then `l = 2e - κ` pairs
nontrivially with `P`. -/
theorem exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg_intFundamentalClass
    {e κ : (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of N)) 2).hom)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of N)) 2).hom)
    (hd : 0 ≤ (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of N)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN))) e e -
      (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of N)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN))) κ e)
    {P : Submodule K (K ⊗[ℤ] (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)}
    (hP : (QuadraticMap.restrict
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ TopCat.of N)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
              (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
              (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN)))))) P).PosDef)
    (hsig : sigPos
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ TopCat.of N)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
              (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
              (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN)))))) ≤
      finrank K P) :
    ∃ h ∈ P, (LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of N)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN)))))
        (1 ⊗ₜ ((2 : ℤ) • e - κ)) h ≠ 0 :=
  have := oN.finite_tensorProduct_singularCohomology_addCircle p hN K
  exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg _ hκ he hd
    (oN.nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle p hN K) hP hsig

end TauCeti.SeibergWitten
