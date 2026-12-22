/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing

/-!
# The cup pairing of `(ℝ / pℤ) × Y` is even

Let `N` be a compact oriented four-manifold with a continuous map `f : N → (ℝ / pℤ) × Y` whose
image of the integral fundamental class is a cross product, `f_*[N]_ℤ = [ℝ / pℤ] × y` for a class
`y ∈ H₃(Y; ℤ)`. Through `TauCeti.HomologicalOrientation.cupPairing_apply_eq_singularCupPairing`
the cup pairing `TauCeti.HomologicalOrientation.cupPairing` against `f_*[N]` is the cup pairing
with unit coefficients against `[ℝ / pℤ] × y`, whose squares are even
(`TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross`). Hence the cup pairing on
`H²((ℝ / pℤ) × Y; ℤ)` is even.

## Main results

* `TauCeti.HomologicalOrientation.even_cupPairing_self_addCircleProd`: against a class
  `f_*[N]_ℤ = [ℝ / pℤ] × y`, the cup pairing of `(ℝ / pℤ) × Y` on `H²` is even.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TauCeti

namespace HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N]

/- Cohomology and homology with unit coefficients are taken with the `ℤ`-linear structure
`ModuleCat.instLinear` of a category of modules, as in `TopCat.singularCupPairing`. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **The cup pairing of `(ℝ / pℤ) × Y` is even.** For a compact oriented four-manifold
`f : N → (ℝ / pℤ) × Y` with `f_*[N]_ℤ = [ℝ / pℤ] × y` for a class `y ∈ H₃(Y; ℤ)`, every class
`x ∈ H²((ℝ / pℤ) × Y; ℤ)` has even square `⟨x ⌣ x, f_*[N]⟩`. -/
theorem even_cupPairing_self_addCircleProd (o : HomologicalOrientation N E 4)
    (hn : Module.finrank ℝ E = 4) {p : ℝ} [Fact (0 < p)] {Y : TopCat.{0}}
    (f : C(N, ((TopCat.of (AddCircle p) ⊗ Y : TopCat.{0}) : Type)))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (hf : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hn) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) Y 1 3 4 rfl
        (AddCircle.fundamentalClass p) y)
    (x : (TopCat.of (AddCircle p) ⊗ Y).integralCohomology 2) :
    Even (o.cupPairing hn f 2 rfl x x) := by
  rw [cupPairing_apply_eq_singularCupPairing,
    hf.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)]
  exact TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross _ _

end HomologicalOrientation

end TauCeti
