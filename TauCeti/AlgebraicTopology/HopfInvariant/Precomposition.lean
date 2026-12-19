/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Comp
public import TauCeti.AlgebraicTopology.HopfInvariant.Basic

/-!
# Precomposition and the Hopf invariant

For `f : S²ⁿ⁺³ → Sⁿ⁺²` and a self-map `g` of `S²ⁿ⁺³` of degree `a`, the map
`TauCeti.sphereMappingConeCompMap f g` from the two-cell complex of `f ∘ g` to that of `f` pulls the
generator `u` of `Hⁿ⁺²` back to the generator `u'`, and the generator `v` of `H²ⁿ⁺⁴` back to
`a • v'`. Naturality of the cup product then gives `u' ⌣ u' = H(f) • a • v'`, that is,
**`H(f ∘ g) = deg g * H(f)`** (`TauCeti.hopfInvariant_comp`). Precomposing with a map of degree
`-1`, such as a reflection, therefore changes the sign of the Hopf invariant: this corrects the
orientation of the source sphere.

## Main declarations

* `TauCeti.hopfInvariant_comp`: `H(f ∘ g) = deg g * H(f)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.B (properties of the Hopf invariant).
-/

public section

noncomputable section

open CategoryTheory Metric

namespace TauCeti

section Hopf

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1))

attribute [local instance 1100] ModuleCat.instLinear

/-- **Precomposition multiplies the Hopf invariant by the degree.** If `g : S²ⁿ⁺³ → S²ⁿ⁺³` has
degree `a`, that is, acts on `H₂ₙ₊₃(S²ⁿ⁺³; ℤ)` as multiplication by `a`, then
`H(f ∘ g) = a * H(f)` for every `f : S²ⁿ⁺³ → Sⁿ⁺²`. -/
theorem hopfInvariant_comp {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 3)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g) = a • 𝟙 _) :
    hopfInvariant h (f.comp g) = a * hopfInvariant h f := by
  have hk : n + 1 + 1 < 2 * n + 3 := by omega
  rw [hopfInvariant_eq_iff,
    ← singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeSphereClass h hk f g,
    TopCat.singularCup_naturality, singularCup_sphereMappingConeSphereClass_self, map_zsmul,
    singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeTopCellClass h hk f g ℤ hg,
    smul_smul, mul_comm (hopfInvariant h f) a]

end Hopf

end TauCeti
