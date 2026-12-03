/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Cap

/-!
# Capping `[ℝ / pℤ] × y` with a class pulled back from `Y`

Let `Y` be a space and `X = (ℝ / pℤ) × Y`, with integral singular homology and cohomology. For the
circuit class `[ℝ / pℤ] = AddCircle.fundamentalClass p` and a class `y ∈ H_{j+q}(Y; ℤ)`, the
homology cross product `[ℝ / pℤ] × y` lies in `H_{j+q+1}(X; ℤ)`. This file computes its cap
product with the pull-back `pr₂^* ψ` of a class `ψ ∈ Hʲ(Y; ℤ)`:

`([ℝ / pℤ] × y) ⌢ pr₂^* ψ = (-1)ʲ [ℝ / pℤ] × (y ⌢ ψ)`

(`TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle`).

For a closed oriented three-manifold `Y` with fundamental class `y = [Y]`, the class
`[ℝ / pℤ] × [Y]` is the fundamental class of `X` for the orientation of increasing `s` followed
by that of `Y` (`TauCeti.HomologicalOrientation.fundamentalClass_prod`, once `[ℝ / pℤ]` is
identified with the fundamental class of the oriented circle). Capping with it is Poincaré
duality, and for `j = 2` the sign is `+1`: the Poincaré dual of a class `pr₂^* e` pulled back from
`Y` is the cross product `[ℝ / pℤ] × PD_Y(e)` of the circle with the Poincaré dual of `e` in `Y`,
with the plus sign of cross and cap. Pairing this class with a second pulled-back class `pr₂^* w`
gives `⟨pr₂^* w ⌣ pr₂^* e, [ℝ / pℤ] × [Y]⟩ = 0`, since the summand of `H²(X; ℤ)` pulled back from
`Y` is isotropic (`TopCat.singularCupPairing_snd_snd_addCircle_singularHomologyCross`).

The identity is the case `d = 0` of the corresponding identity for `Sᵈ⁺¹ × Y`
(`TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_sphere`), carried
to `(ℝ / pℤ) × Y` along a homeomorphism `e : S¹ ≅ ℝ / pℤ` sending the standard generator of
`H₁(S¹; ℤ)` to the circuit class (`AddCircle.exists_iso_sphere`). The homeomorphism `e × 𝟙`
commutes with the projections to `Y`, carries cross products to cross products
(`TopCat.singularHomologyCross_naturality`) and, by the projection formula
(`TopCat.singularCapLinearMap_naturality`), cap products with pulled-back classes to cap
products.

## Main results

* `TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle`:
  `([ℝ / pℤ] × y) ⌢ pr₂^* ψ = (-1)ʲ [ℝ / pℤ] × (y ⌢ ψ)`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 5, Section 6 (the slant and
  cap products of cross products).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (cap products and Poincaré duality) and Section 3.B (cross products).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

-- The cohomology of products with spheres is developed over a commutative ring `k`, with the
-- linear structure of `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the
-- `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

namespace TopCat

variable {p : ℝ} [Fact (0 < p)]

/-- **Capping `[ℝ / pℤ] × y` with a class pulled back from `Y`**: for the circuit class
`[ℝ / pℤ]`, a class `y ∈ H_{j+q}(Y; ℤ)` and a class `ψ ∈ Hʲ(Y; ℤ)`,
`([ℝ / pℤ] × y) ⌢ pr₂^* ψ = (-1)ʲ [ℝ / pℤ] × (y ⌢ ψ)`, where the cross products are read with
coefficients `ℤ` through `ℤ ⊗ ℤ ≅ ℤ`. For `j = 2` and the fundamental class `y = [Y]` of a closed
oriented three-manifold, this says that the Poincaré dual of `pr₂^* ψ` against `[ℝ / pℤ] × [Y]`
is `[ℝ / pℤ] × PD_Y(ψ)`. -/
theorem singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle
    (Y : TopCat.{0}) {j q m n : ℕ} (hn : 1 + (j + q) = n) (hm : 1 + q = m)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + q)).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (ψ : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) j) :
    (TopCat.of (AddCircle p) ⊗ Y).singularCapLinearMap ℤ (p := j) (q := m) (by omega)
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app (TopCat.of (AddCircle p) ⊗ Y)
          (singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 (j + q) n hn (AddCircle.fundamentalClass p ⊗ₜ y)))
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) j ψ) =
      ((-1 : ℤ) ^ j) •
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).map
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app (TopCat.of (AddCircle p) ⊗ Y)
          (singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 q m hm
            (AddCircle.fundamentalClass p ⊗ₜ
              Y.singularCapLinearMap ℤ (rfl : j + q = j + q) y ψ)) := by
  obtain ⟨e, he⟩ := AddCircle.exists_iso_sphere p
  set E : sphere.{0} 1 ⊗ Y ⟶ TopCat.of (AddCircle p) ⊗ Y := e.hom ⊗ₘ 𝟙 Y
  -- `e × 𝟙` carries the cross product `γ × x` with the sphere generator `γ` to `[ℝ / pℤ] × x`
  have hcross : ∀ {r s : ℕ} (hr : 1 + r = s)
      (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y),
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) s).map
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app (TopCat.of (AddCircle p) ⊗ Y)
          (singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 r s hr (AddCircle.fundamentalClass p ⊗ₜ x)) =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) s).obj (𝟙_ (ModuleCat.{0} ℤ))).map E).hom
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) s).map
            (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app (sphere.{0} 1 ⊗ Y)
            (singularHomologyCross (sphere.{0} 1) Y (𝟙_ (ModuleCat.{0} ℤ))
              (𝟙_ (ModuleCat.{0} ℤ)) 1 r s hr
              (TauCeti.singularHomologyTopCatSphereGenerator ℤ 0 ⊗ₜ x))) := by
    intro r s hr x
    have hnat := ConcreteCategory.congr_hom
      (singularHomologyCross_naturality e.hom (𝟙 Y) (𝟙_ (ModuleCat.{0} ℤ))
        (𝟙_ (ModuleCat.{0} ℤ)) 1 r s hr)
      (TauCeti.singularHomologyTopCatSphereGenerator ℤ 0 ⊗ₜ x)
    simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, he] at hnat
    rw [hnat, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      NatTrans.naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- `pr₂ ∘ (e × 𝟙) = pr₂`, so `(e × 𝟙)^* pr₂^* ψ = pr₂^* ψ`
  have hsnd : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) E j
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) j ψ) =
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ Y) j ψ := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
  rw [hcross, hcross, ← singularCapLinearMap_naturality, hsnd,
    singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_sphere Y
      (d := 0) (by omega) (by omega), map_zsmul, show (0 + 1) * j = j by omega]

end TopCat
