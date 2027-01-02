/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing

/-!
# Cup pairings of `(ℝ / pℤ) × Y` and of angular classes

Let `N` be a compact oriented four-manifold with a continuous map `f : N → (ℝ / pℤ) × Y` whose
image of the integral fundamental class is a cross product, `f_*[N]_ℤ = [ℝ / pℤ] × y` for a class
`y ∈ H₃(Y; ℤ)`. Through `TauCeti.HomologicalOrientation.cupPairing_apply_eq_singularCupPairing`
the cup pairing `TauCeti.HomologicalOrientation.cupPairing` against `f_*[N]` is the cup pairing
with unit coefficients against `[ℝ / pℤ] × y`, whose squares are even
(`TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross`). Hence the cup pairing on
`H²((ℝ / pℤ) × Y; ℤ)` is even.

For continuous maps `f`, `f' : X → ℝ / ℤ` on any space, if `(f, f')` carries a class
`z ∈ H₂(X; ℤ)` to `n` times the class of the torus, then the cup product of the pullbacks of the
angular class of the circle takes a multiple of `n` as its value on `z`.

## Main results

* `TauCeti.HomologicalOrientation.even_cupPairing_self_addCircleProd`: against a class
  `f_*[N]_ℤ = [ℝ / pℤ] × y`, the cup pairing of `(ℝ / pℤ) × Y` on `H²` is even.
* `TauCeti.dvd_singularCupPairing_singularCohomologyMap_angularClass`: the cup product of the
  pulled back angular classes on a class of degree `n` is a multiple of `n`.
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

section AngularClass

open TauCeti.TopCat

-- The cup pairing with unit coefficients is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

/-- **Cup products of angular classes on a class of degree `n`.** If `(f, f') : X → ℝ / ℤ × ℝ / ℤ`
carries `z ∈ H₂(X; ℤ)` to `n` times the class of the torus, then the cup product
`f^* θ ⌣ f'^* θ` of the pullbacks of the angular class `θ` of the circle takes a multiple of `n` as
its value on `z`. -/
theorem dvd_singularCupPairing_singularCohomologyMap_angularClass {X : Type} [TopologicalSpace X]
    {f f' : C(X, AddCircle (1 : ℝ))} {n : ℤ}
    {z : ((singularChains ℤ).obj (TopCat.of X)).homology 2}
    (hz : ContinuousMap.singularHomologyMap ℤ 2 (f.prodMk f') z =
      n • addCircleProdFundamentalClass 1 1) :
    n ∣ (TopCat.of X).singularCupPairing ℤ (p := 1) (q := 1) (n := 2) rfl z
      (TopCat.singularCohomologyMap (TopCat.ofHom f) 1 (AddCircle.angularClass 1))
      (TopCat.singularCohomologyMap (TopCat.ofHom f') 1 (AddCircle.angularClass 1)) := by
  let fst : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := .fst
  let snd : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := .snd
  let u := TopCat.singularCohomologyMap (TopCat.ofHom fst) 1 (AddCircle.angularClass 1)
  let v := TopCat.singularCohomologyMap (TopCat.ofHom snd) 1 (AddCircle.angularClass 1)
  have hfst : fst.comp (f.prodMk f') = f := ContinuousMap.ext fun _ ↦ rfl
  have hsnd : snd.comp (f.prodMk f') = f' := ContinuousMap.ext fun _ ↦ rfl
  have hu : TopCat.singularCohomologyMap (TopCat.ofHom f) 1 (AddCircle.angularClass 1) =
      TopCat.singularCohomologyMap (TopCat.ofHom (f.prodMk f')) 1 u := by
    rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
      hfst]
  have hv : TopCat.singularCohomologyMap (TopCat.ofHom f') 1 (AddCircle.angularClass 1) =
      TopCat.singularCohomologyMap (TopCat.ofHom (f.prodMk f')) 1 v := by
    rw [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
      hsnd]
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hz
  rw [hu, hv]
  -- Evaluation of a class of degree two, as a linear map on the homology of the torus.
  let φ := ((TopCat.of (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))).singularKronecker ℤ 2
    ((TopCat.of _).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
      1 1 2 rfl u v)).hom
  exact ⟨φ (addCircleProdFundamentalClass 1 1),
    (TopCat.singularCupPairing_naturality ℤ (TopCat.ofHom (f.prodMk f')) (p := 1) (q := 1) (n := 2)
      rfl z u v).trans ((TopCat.singularCupPairing_apply ..).trans
        ((congrArg φ hz).trans ((map_zsmul φ n _).trans (smul_eq_mul _ _))))⟩

end AngularClass

end TauCeti
