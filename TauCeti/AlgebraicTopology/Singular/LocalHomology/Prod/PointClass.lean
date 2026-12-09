/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

/-!
# The cross product of the classes of two points

In degree zero, the class of a point `x` in `H₀(X; R)` is the image of the coefficient under the
point section (`TauCeti.singularHomology₀Section`), and its image in the local homology
`H₀(X, X ∖ S; R)` along a set `S` is the point class `TauCeti.localHomologyPointClass`. With
integral coefficients, the cross product of the classes of two points is the class of the pair:

* in absolute homology, `[x] × [y] = [(x, y)]` in `H₀(X × Y; ℤ)`
  (`TopCat.singularHomologyCrossBilinear_singularHomology₀Section`), since the cross product with
  the class of a point is the inclusion of the first factor at that point
  (`TopCat.singularHomology₀Section_singularHomologyCross`);
* in local homology, the local cross product of the point classes of `x` along `S` and of `y`
  along `T` is the point class of `(x, y)` along `S × T`
  (`TauCeti.localHomologyCross_localHomologyPointClass`).

So the product of the zero-dimensional orientations given by signs `s x` and `t y`, such as the
orientations of spaces of rigid Morse trajectories by the signs of the trajectories, has local
orientation `s x * t y` times the class of the pair.

## Main results

* `TopCat.singularHomologyCrossBilinear_singularHomology₀Section`: the cross product of the classes
  of two points is the class of the pair.
* `TauCeti.localHomologyCross_localHomologyPointClass`: the local cross product of two point
  classes is the point class of the pair.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set TopPair

namespace TopCat

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- **The cross product of the classes of two points is the class of the pair**: with integral
coefficients, `[x] × [y] = [(x, y)]` in `H₀(M × N; ℤ)`. -/
theorem singularHomologyCrossBilinear_singularHomology₀Section (x : M) (y : N) :
    singularHomologyCrossBilinear ℤ (of M) (of N) 0 0 (0 + 0) rfl
        (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := of M) x (1 : ℤ))
        (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := of N) y (1 : ℤ)) =
      TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := of (M × N)) (x, y) (1 : ℤ) := by
  -- The cross product with `[y]` is the inclusion of `M` at `y`, after the coefficient maps.
  have h := congr(($(singularHomology₀Section_singularHomologyCross (of M) (of N)
    (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 0 y (𝟙 _))).hom
      (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := of M) x (1 : ℤ)))
  refine (singularHomologyCrossBilinear_apply ℤ _ _ 0 0 (0 + 0) rfl _ _).trans ?_
  simp only [Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  erw [h]
  -- The coefficient maps and the inclusion carry the class of `x` to the class of `(x, y)`.
  have key : TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := of M) x ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).map
        ((ρ_ (𝟙_ (ModuleCat ℤ))).inv ≫ 𝟙_ (ModuleCat ℤ) ◁ 𝟙 (𝟙_ (ModuleCat ℤ)))).app _ ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
        (𝟙_ (ModuleCat ℤ) ⊗ 𝟙_ (ModuleCat ℤ))).map
          (CartesianMonoidalCategory.lift (𝟙 (of M)) (ofHom (ContinuousMap.const M y))) ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).map
        (λ_ (𝟙_ (ModuleCat ℤ))).hom).app _ =
      ((ρ_ (𝟙_ (ModuleCat ℤ))).inv ≫ 𝟙_ (ModuleCat ℤ) ◁ 𝟙 (𝟙_ (ModuleCat ℤ)) ≫
        (λ_ (𝟙_ (ModuleCat ℤ))).hom) ≫
        TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := of (M × N)) (x, y) := by
    rw [TauCeti.singularHomology₀Section_coefficient_naturality_assoc,
      TauCeti.singularHomology₀Section_naturality_assoc,
      TauCeti.singularHomology₀Section_coefficient_naturality]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  have := congr(($key).hom (1 : ℤ))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

end TopCat

namespace TauCeti

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- Changing the coefficients from `ULift ℤ` to `ℤ` carries the class of a point to the class of
the point. -/
@[simp]
theorem uliftIntHomologyIso_hom_singularHomology₀Section (x : M) :
    (uliftIntHomologyIso (TopCat.of M) 0).hom
        (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x 1) =
      singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of M) x (1 : ℤ) := by
  have h := congr(($(singularHomology₀Section_coefficient_naturality uliftIntIso.hom
    (X := TopCat.of M) x)).hom 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [uliftIntIso_hom_apply] at h
  rw [uliftIntHomologyIso_hom]
  exact h

/-- **The local cross product of two point classes is the point class of the pair.** For
`S ⊆ M` and `T ⊆ N`, the local cross product of the classes of `x` in `H₀(M, M ∖ S; ℤ)` and of `y`
in `H₀(N, N ∖ T; ℤ)` is the class of `(x, y)` in `H₀(M × N, M × N ∖ S × T; ℤ)`. -/
@[simp]
theorem localHomologyCross_localHomologyPointClass (S : Set M) (T : Set N) (x : M) (y : N) :
    localHomologyCross S T 0 0
        (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) S x 1 ⊗ₜ
          localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) T y 1) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (S ×ˢ T) (x, y) 1 := by
  have e : (uliftIntHomologyIso (TopCat.of (M × N)) (0 + 0)).inv
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) 0 0 (0 + 0) rfl
        ((uliftIntHomologyIso (TopCat.of M) 0).hom
          (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x 1))
        ((uliftIntHomologyIso (TopCat.of N) 0).hom
          (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of N) y 1))) =
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of (M × N)) (x, y)
        1 := by
    rw [uliftIntHomologyIso_hom_singularHomology₀Section,
      uliftIntHomologyIso_hom_singularHomology₀Section,
      TopCat.singularHomologyCrossBilinear_singularHomology₀Section,
      ← uliftIntHomologyIso_hom_singularHomology₀Section]
    exact Iso.hom_inv_id_apply (uliftIntHomologyIso (TopCat.of (M × N)) 0) _
  -- The point classes are the images of the point sections in local homology.
  simp only [localHomologyPointClass_def]
  refine (localHomologyCross_singularHomologyπ_tmul S T 0 0
    (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x 1)
    (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of N) y 1)).trans ?_
  rw [e]
  rfl

end TauCeti
