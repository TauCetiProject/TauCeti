/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Comp.Left
public import TauCeti.AlgebraicTopology.HopfInvariant.Basic

/-!
# Postcomposition and the Hopf invariant

For `f : S²ⁿ⁺³ → Sⁿ⁺²` and a self-map `g` of `Sⁿ⁺²` of degree `b` fixing the pole, the map
`TauCeti.sphereMappingConeCompLeftMap f g` from the two-cell complex of `f` to that of `g ∘ f`
pulls the generator `u'` of `Hⁿ⁺²` back to `b • u`, and the generator `v'` of `H²ⁿ⁺⁴` back to `v`.
Naturality and bilinearity of the cup product then turn `u' ⌣ u' = H(g ∘ f) • v'` into
`b² • (u ⌣ u) = H(g ∘ f) • v`, that is, **`H(g ∘ f) = (deg g)² * H(f)`**
(`TauCeti.hopfInvariant_comp_left`). Together with the precomposition law
`H(f ∘ g) = deg g * H(f)` (`TauCeti.hopfInvariant_comp`), this describes the Hopf invariant under
change of orientation: postcomposing with a self-map of the target sphere of degree `-1` fixing the
pole leaves it unchanged, while precomposing with a self-map of the source sphere of degree `-1`
changes its sign.

The pole condition makes `TauCeti.sphereMappingConeCompLeftMap f g` cellular
(`TauCeti.isCellular_sphereMappingConeCompLeftMap`), so that its effect on the class of the top
cell can be read off cellular chains; the factor `b` on the bottom class needs no such condition.
Taking the pole as the basepoint of `Sⁿ⁺²`, the condition says that `g` is a based map.

## Main declarations

* `TauCeti.hopfInvariant_comp_left`: `H(g ∘ f) = (deg g)² * H(f)` for `g` fixing the pole.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.B (properties of the Hopf invariant).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Metric

namespace TauCeti

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

attribute [local instance 1100] ModuleCat.instLinear

/-- **Postcomposition multiplies the Hopf invariant by the square of the degree.** If
`g : Sⁿ⁺² → Sⁿ⁺²` fixes the pole and has degree `b`, that is, acts on `Hₙ₊₂(Sⁿ⁺²; ℤ)` as
multiplication by `b`, then `H(g ∘ f) = b² * H(f)` for every `f : S²ⁿ⁺³ → Sⁿ⁺²`. -/
theorem hopfInvariant_comp_left {b : ℤ} (hg₀ : g (spherePolePoint h) = spherePolePoint h)
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1 + 1)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g) = b • 𝟙 _) :
    hopfInvariant h (g.comp f) = b ^ 2 * hopfInvariant h f := by
  have hk : n + 1 + 1 < 2 * n + 3 := by omega
  -- the cup product is additive in its first argument; evaluation at `y` is additive too
  have hsmul (c : ℤ) (x y : (TopCat.of (sphereMappingCone f)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1 + 1)) :
      (TopCat.of (sphereMappingCone f)).singularCup ℤ (λ_ _).inv (λ_ _).hom (n + 1 + 1)
          (n + 1 + 1) (2 * n + 3 + 1) (by omega) (c • x) y =
        c • (TopCat.of (sphereMappingCone f)).singularCup ℤ (λ_ _).inv (λ_ _).hom (n + 1 + 1)
          (n + 1 + 1) (2 * n + 3 + 1) (by omega) x y := by
    rw [map_zsmul, ← LinearMap.applyₗ_apply_apply y, map_zsmul, LinearMap.applyₗ_apply_apply]
  -- pull the defining relation `u' ⌣ u' = H(g ∘ f) • v'` back to the two-cell complex of `f`
  have key := congrArg
    (TopCat.singularCohomologyMap (TopCat.ofHom (sphereMappingConeCompLeftMap f g)) (2 * n + 3 + 1))
    (singularCup_sphereMappingConeSphereClass_self h (g.comp f))
  rw [← TopCat.singularCup_naturality,
    singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeSphereClass h hk f g ℤ hg,
    hsmul, map_zsmul, singularCup_sphereMappingConeSphereClass_self, smul_smul, smul_smul,
    map_zsmul,
    singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeTopCellClass h hk f g ℤ hg₀]
    at key
  -- `key : (b * (b * H(f))) • v = H(g ∘ f) • v`; read off the coefficients
  have := congrArg (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f ℤ
    (𝟙_ (ModuleCat.{0} ℤ))) key
  rw [map_zsmul, map_zsmul,
    sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass,
    zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one, Int.cast_id, Int.cast_id] at this
  rw [← this]
  ring

end TauCeti
