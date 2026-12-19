/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.AddCircle

/-!
# Classes of `(ℝ / pℤ) × Y` detected on the tori over loops of `Y`

A class `φ ∈ H²((ℝ / pℤ) × Y; M)` of a path-connected space `Y` is pulled back from `Y` exactly
when it vanishes on the cross product `[ℝ / pℤ] × γ_*[S¹]` for every loop `γ : ℝ / ℤ → Y`, the
class of the torus `(s, t) ↦ (s, γ t)`
(`TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker`). Indeed `φ`
is pulled back exactly when its slant product `φ / [ℝ / pℤ] ∈ H¹(Y; M)` vanishes
(`TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff`), a class of `H¹` is determined by its
Kronecker pairings (`TopCat.singularCohomology_one_ext`), the pairing of the slant product with
`c` is the pairing of `φ` with `[ℝ / pℤ] × c` (`TopCat.singularKronecker_singularSlant`), and every
class `c ∈ H₁(Y; ℤ)` is the image `γ_*[S¹]` of the circuit class `[S¹] = AddCircle.fundamentalClass
1` under a loop `γ` (`TauCeti.exists_singularHomologyMap_fundamentalClass_eq`).

This is how a class on `S¹ × Y` is shown to be pulled back by evaluating it on closed surfaces:
for the first Chern class of a Hermitian line it reduces integral pullback to curvature integrals
over tori.

## Main results

* `TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker`: a class of
  `H²((ℝ / pℤ) × Y; M)` is pulled back from `Y` if and only if it vanishes on the tori over the
  loops of `Y`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.B (cross and slant products).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

namespace TopCat

variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

variable {p : ℝ} [Fact (0 < p)] {M : ModuleCat.{0} ℤ}

/-- **A class of `(ℝ / pℤ) × Y` is pulled back exactly when it vanishes on the tori over the loops
of `Y`.** For a path-connected space `Y`, a class `φ ∈ H²((ℝ / pℤ) × Y; M)` is pulled back from `Y`
if and only if `⟨φ, [ℝ / pℤ] × γ_*[S¹]⟩ = 0` for every continuous loop `γ : ℝ / ℤ → Y`, the cross
product being the class of the torus `(s, t) ↦ (s, γ t)`. -/
theorem mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker
    (φ : (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 2) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := M) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      ∀ γ : C(UnitAddCircle, Y),
        (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularKronecker ℤ 2 φ
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 1 2
            rfl (AddCircle.fundamentalClass p)
            (ContinuousMap.singularHomologyMap ℤ 1 γ (AddCircle.fundamentalClass 1))) = 0 := by
  -- The pairing of `φ` with `[ℝ / pℤ] × c` is that of its slant product by `[ℝ / pℤ]` with `c`.
  have hslant (c : ((singularChains ℤ).obj (TopCat.of Y)).homology 1) :
      (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularKronecker ℤ 2 φ
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 1 2
            rfl (AddCircle.fundamentalClass p) c) =
        (TopCat.of Y).singularKronecker ℤ 1
          (singularSlant ℤ M _ _ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl
            (AddCircle.fundamentalClass p) φ) c := by
    rw [singularHomologyCrossBilinear_apply]
    -- Term mode: the cross product lands in `Hₙ` written through `singularChains`, the Kronecker
    -- map reads it through `singularHomologyFunctor`, and the two agree only after unfolding.
    exact (singularKronecker_singularSlant M (TopCat.of (AddCircle p))
      (TopCat.of Y) (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl (AddCircle.fundamentalClass p) φ
      c).symm
  rw [mem_range_singularCohomologyMap_snd_addCircle_iff (n := 1)]
  -- In both directions the last step evaluates the zero pairing `0 : H₁ ⟶ M` of `ModuleCat` at a
  -- class, by `LinearMap.zero_apply`: elaborated as a term, since the class is written through
  -- `singularChains` and the pairing's domain through `singularHomologyFunctor`.
  refine ⟨fun h γ ↦ by rw [hslant, h, map_zero]; exact LinearMap.zero_apply _, fun h ↦ ?_⟩
  refine (TopCat.of Y).singularCohomology_one_ext fun c ↦ ?_
  obtain ⟨γ, rfl⟩ := TauCeti.exists_singularHomologyMap_fundamentalClass_eq c
  rw [← hslant, h γ, map_zero]
  exact (LinearMap.zero_apply _).symm

end TopCat
