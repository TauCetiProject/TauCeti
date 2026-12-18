/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.FiniteDimensional
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.FiniteDimensional
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.PointTwist
public import TauCeti.Topology.Sheaves.Cech.Skyscraper.Quotient

/-!
# The cohomology sequence of a point twist

For a divisor `D` on a compact Hausdorff complex curve and a point `x`, the point-twist
sequence gives the six-term exact sequence

`0 → O(D)(X) → O(D+x)(X) → ℂ → H¹(O(D)) → H¹(O(D+x)) → 0`.

This is the six-term sequence of a short exact sequence of sheaves ending in a skyscraper
(`CategoryTheory.ShortComplex.ShortExact.skyscraperConnecting`), applied to the point-twist
sequence, whose third term is the skyscraper with value `ℂ` at `x`.

Here cohomology is cover-colimit Čech cohomology with complex-vector-space coefficients.
The scalar map is the actual newly permitted coordinate coefficient, not an abstract quotient
map. The sequence ends because a skyscraper has no positive Čech cohomology, not because of
any assumption on the cohomological dimension of the curve. No finiteness of `H¹` is assumed
in the exactness statements. Consequently finiteness of the first cohomology is unchanged by
adding a point; when it is finite, adding a point raises `h⁰ - h¹` by one. These are the
point-twist steps in the Euler-characteristic calculation for divisor sheaves.

The cohomology of `O(0)` is that of the holomorphic structure sheaf
(`TauCeti.RiemannSurface.divisorCechCohomologyZeroIso`). Since every divisor is reached from `0`
by point twists, finiteness of `H¹(O(D))` does not depend on `D`
(`TauCeti.RiemannSurface.finiteDimensional_divisorCechCohomology_one_iff`). On a compact Hausdorff
Riemann surface `H¹(X, 𝒪)` is finite-dimensional
(`TauCeti.RiemannSurface.finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules`),
so `H¹(O(D))` is finite-dimensional for every divisor
(`TauCeti.RiemannSurface.finiteDimensional_divisorCechCohomology_one`).

On a compact connected curve the degree-zero cohomology of `𝒪(D)` has the dimension of its global
sections (`TauCeti.RiemannSurface.finrank_divisorCechCohomology_zero`).
Isomorphic sheaves of complex vector spaces have Čech cohomology of the same dimension
(`TauCeti.RiemannSurface.finrank_cechCohomology_eq_of_iso`).

Where `D + [x]` vanishes at `x`, the new coefficient of a global section is its value at `x`
(`TauCeti.RiemannSurface.pointTwistGlobalCoefficient_eq_apply`). For `𝒪(-[x]) → 𝒪` the constant
sections are a right inverse of the coefficient map
(`TauCeti.RiemannSurface.pointTwistGlobalCoefficient_pointTwistConstSection`). On a compact
connected curve `h⁰(𝒪) = 1`, so that coefficient map is bijective.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §16.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Iso

omit [ChartedSpace ℂ X]

variable {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}

/-- Isomorphic sheaves of complex vector spaces have Čech cohomology of the same dimension in
every degree. -/
theorem finrank_cechCohomology_eq_of_iso (e : F ≅ G) (n : ℕ) :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj F.obj) =
      Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj G.obj) :=
  ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso e)).toLinearEquiv.finrank_eq

end Iso

/-- Cover-colimit Čech cohomology of the divisor sheaf, with its complex vector space
structure. In degree zero it identifies with the divisor's global sections. -/
abbrev divisorCechCohomology (D : WeilDivisor X) (n : ℕ) : ModuleCat.{0} ℂ :=
  (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj (divisorSheaf D).obj

/-- Degree-zero divisor cohomology has the dimension of the divisor's global sections. -/
@[simp]
theorem finrank_divisorCechCohomology_zero (D : WeilDivisor X) :
    Module.finrank ℂ (divisorCechCohomology D 0) =
      Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) :=
  (cechCohomologyZeroIso (divisorSheaf D)).toLinearEquiv.finrank_eq.symm

/-- On a compact connected complex curve, degree-zero divisor cohomology is
finite-dimensional. -/
instance finiteDimensional_divisorCechCohomology_zero [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    [CompactSpace X] (D : WeilDivisor X) :
    FiniteDimensional ℂ (divisorCechCohomology D 0) :=
  (cechCohomologyZeroIso (divisorSheaf D)).toLinearEquiv.finiteDimensional

variable (D : WeilDivisor X) (x : X)

/-- The new coordinate coefficient of a global section of `O(D+x)`. -/
def pointTwistGlobalCoefficient :
    (divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤) →ₗ[ℂ] ℂ :=
  (divisorSections.pointTwistCoefficient D ⊤ ⟨x, trivial⟩).comp
    (divisorSheafSectionsEquiv _ ⊤).toLinearMap

/-- The global coefficient is computed by the native divisor-section coefficient map. -/
@[simp]
theorem pointTwistGlobalCoefficient_apply
    (f : (divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤)) :
    pointTwistGlobalCoefficient D x f = divisorSections.pointTwistCoefficient D ⊤
      ⟨x, trivial⟩ (divisorSheafSectionsEquiv _ ⊤ f) := (rfl)

/-- The map on Čech cohomology induced by the inclusion `O(D) → O(D+x)`. -/
def pointTwistCohomologyMap (n : ℕ) :
    divisorCechCohomology D n →ₗ[ℂ] divisorCechCohomology (D + WeilDivisor.ofPoint x) n :=
  ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map
    (divisorSheafMapOfLE (WeilDivisor.le_add_ofPoint D x)).hom).hom

/-- The map on cohomology is induced by the native divisor inclusion. -/
theorem pointTwistCohomologyMap_def (n : ℕ) :
    pointTwistCohomologyMap D x n =
      ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map
        (divisorSheafMapOfLE (WeilDivisor.le_add_ofPoint D x)).hom).hom := (rfl)

variable {D x} in
/-- Where `D + [x]` vanishes at `x`, the newly permitted coefficient at `x` of a global section of
`𝒪(D + [x])` is its value at `x`. -/
theorem pointTwistGlobalCoefficient_eq_apply (hD : D x = -1)
    (f : (divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤)) :
    pointTwistGlobalCoefficient D x f = (divisorSheafSectionsEquiv _ ⊤ f).val ⟨x, trivial⟩ :=
  divisorSections.pointTwistCoefficient_eq_apply (x := ⟨x, trivial⟩) hD _

/-- The constant function `c` as a global section of `𝒪(-[x] + [x])`
(`coe_divisorSheafSectionsEquiv_pointTwistConstSection`). It is a right inverse of the newly
permitted coefficient at `x` (`pointTwistGlobalCoefficient_pointTwistConstSection`). -/
def pointTwistConstSection (c : ℂ) :
    (divisorSheaf (-WeilDivisor.ofPoint x + WeilDivisor.ofPoint x)).obj.obj (op ⊤) :=
  (divisorSheafSectionsEquiv _ ⊤).symm ⟨(fun _ : X ↦ c) ∘ Subtype.val,
    comp_val_mem_divisorSections fun _ _ ↦
      (isDivisorSectionAt_iff_of_eq_zero (by simp)).2 contMDiffAt_const⟩

/-- The constant section `c` of `𝒪(-[x] + [x])` is the constant function `c` on `X`. -/
@[simp]
theorem coe_divisorSheafSectionsEquiv_pointTwistConstSection (c : ℂ) :
    (divisorSheafSectionsEquiv _ ⊤ (pointTwistConstSection x c) : (⊤ : Opens X) → ℂ) =
      fun _ ↦ c := by
  rw [pointTwistConstSection, LinearEquiv.apply_symm_apply]
  rfl

/-- The newly permitted coefficient at `x` of the constant section `c` of `𝒪(-[x] + [x])` is `c`:
`pointTwistConstSection x` is a right inverse of `pointTwistGlobalCoefficient (-[x]) x`. -/
@[simp]
theorem pointTwistGlobalCoefficient_pointTwistConstSection (c : ℂ) :
    pointTwistGlobalCoefficient (-WeilDivisor.ofPoint x) x (pointTwistConstSection x c) = c := by
  have h₁ : (WeilDivisor.ofPoint x) x = 1 := WeilDivisor.coeff_ofPoint_self x
  rw [pointTwistGlobalCoefficient_eq_apply (by simp [h₁]),
    coe_divisorSheafSectionsEquiv_pointTwistConstSection]

/-- At a twist of `-[x]`, every scalar is the newly permitted coefficient of a global section of
`𝒪(-[x] + [x])`, namely of the constant section (`pointTwistConstSection`). -/
theorem pointTwistGlobalCoefficient_neg_ofPoint_surjective :
    Function.Surjective (pointTwistGlobalCoefficient (-WeilDivisor.ofPoint x) x) := fun c ↦
  ⟨pointTwistConstSection x c, pointTwistGlobalCoefficient_pointTwistConstSection x c⟩

variable [IsManifold 𝓘(ℂ) 1 X]

variable (X) in
/-- The Čech cohomology of the divisor sheaf `𝒪(0)` is that of the structure sheaf, through the
identification `𝒪(0) ≅ 𝒪` of sheaves. -/
def divisorCechCohomologyZeroIso (n : ℕ) :
    divisorCechCohomology (0 : WeilDivisor X) n ≅
      (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) X).obj :=
  (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso (divisorSheafZeroIso X))

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The isomorphism `Hⁿ(X, 𝒪(0)) ≅ Hⁿ(X, 𝒪)` is the map on cohomology induced by `𝒪(0) ≅ 𝒪`. -/
@[simp]
theorem divisorCechCohomologyZeroIso_hom (n : ℕ) :
    (divisorCechCohomologyZeroIso X n).hom =
      (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map (divisorSheafZeroIso X).hom.hom :=
  (rfl)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The inverse of `Hⁿ(X, 𝒪(0)) ≅ Hⁿ(X, 𝒪)` is the map on cohomology induced by `𝒪 ≅ 𝒪(0)`. -/
@[simp]
theorem divisorCechCohomologyZeroIso_inv (n : ℕ) :
    (divisorCechCohomologyZeroIso X n).inv =
      (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).map (divisorSheafZeroIso X).inv.hom :=
  (rfl)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- `Hⁿ(X, 𝒪(0))` is finite-dimensional exactly when `Hⁿ(X, 𝒪)` is. -/
theorem finiteDimensional_divisorCechCohomology_zero_iff (n : ℕ) :
    FiniteDimensional ℂ (divisorCechCohomology (0 : WeilDivisor X) n) ↔
      FiniteDimensional ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) :=
  ⟨fun _ ↦ (divisorCechCohomologyZeroIso X n).toLinearEquiv.finiteDimensional,
    fun _ ↦ (divisorCechCohomologyZeroIso X n).toLinearEquiv.symm.finiteDimensional⟩

open Classical in
private theorem displayedPointTwist_shortExact :
    (ShortComplex.mk (divisorSheafMapOfLE (WeilDivisor.le_add_ofPoint D x))
      (pointTwistMap D x) (divisorSheafMapOfLE_comp_pointTwistMap D x)).ShortExact :=
  ShortComplex.shortExact_of_iso (pointTwistSequenceIso D x) (pointTwistSequence_shortExact D x)

omit [IsManifold 𝓘(ℂ) 1 X] in
open Classical in
/-- The new coefficient of a global section of `O(D+x)` is its image in the global sections of the
coefficient skyscraper, read as a scalar. -/
private theorem pointTwistGlobalCoefficient_eq_comp :
    pointTwistGlobalCoefficient D x = (ULift.moduleEquiv : ULift ℂ ≃ₗ[ℂ] ℂ).toLinearMap ∘ₗ
      ((pointTwistMap D x).hom.app (op ⊤) ≫ (skyscraperSheafGlobalSectionsIso (X := TopCat.of X)
        x (ModuleCat.of ℂ (ULift ℂ))).hom).hom := by
  ext f
  simpa [pointTwistGlobalCoefficient, skyscraperSheafGlobalSectionsIso_hom] using
    congrArg ULift.down (pointTwistMap_app_apply_of_mem D x (U := ⊤) trivial f).symm

/-- A global section of `O(D+x)` comes from `O(D)` exactly when its new coefficient vanishes. -/
theorem exact_pointTwist_globalSections_coefficient :
    Function.Exact ((divisorSheafMapOfLE (WeilDivisor.le_add_ofPoint D x)).hom.app (op ⊤))
      (pointTwistGlobalCoefficient D x) := by
  classical
  rw [pointTwistGlobalCoefficient_eq_comp, LinearEquiv.postcomp_exact_iff_exact]
  exact (displayedPointTwist_shortExact D x).exact_app_top_skyscraper

section Compact

variable [CompactSpace X] [ConnectedSpace X]

/-- On a compact connected complex curve, in the six-term sequence of `𝒪(-[x]) → 𝒪`, the
coefficient map `H⁰(𝒪(-[x] + [x])) → ℂ` is bijective. -/
theorem pointTwistGlobalCoefficient_neg_ofPoint_bijective :
    Function.Bijective (pointTwistGlobalCoefficient (-WeilDivisor.ofPoint x) x) := by
  have hs := pointTwistGlobalCoefficient_neg_ofPoint_surjective x
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [neg_add_cancel, finrank_divisorSheaf_zero, Module.finrank_self]

end Compact

open Classical in
/-- Scalar coefficients identify with the degree-zero cohomology of the point skyscraper. -/
def pointTwistCoefficientCechIso : ModuleCat.of ℂ ℂ ≅
    (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 0).obj
      (skyscraperSheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ))).obj :=
  (ULift.moduleEquiv : ULift ℂ ≃ₗ[ℂ] ℂ).toModuleIso.symm ≪≫
    (cechCohomologyZeroSkyscraperPresheafIso (X := TopCat.of X)
      (A := ModuleCat.{0} ℂ) x (ModuleCat.of ℂ (ULift ℂ))).symm

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
open Classical in
/-- The coefficient identification is the inverse skyscraper cohomology identification,
after lifting the scalar to the coefficient universe. -/
theorem pointTwistCoefficientCechIso_def :
    pointTwistCoefficientCechIso x =
      (ULift.moduleEquiv : ULift ℂ ≃ₗ[ℂ] ℂ).toModuleIso.symm ≪≫
        (cechCohomologyZeroSkyscraperPresheafIso (X := TopCat.of X)
          (A := ModuleCat.{0} ℂ) x (ModuleCat.of ℂ (ULift ℂ))).symm := by rfl

variable [CompactSpace X] [T2Space X]

open Classical in
/-- The point-twist connecting map sends a prescribed new coefficient to its obstruction to
being realized by a global section of `O(D+x)`. -/
def pointTwistConnecting : ℂ →ₗ[ℂ] divisorCechCohomology D 1 :=
  (displayedPointTwist_shortExact D x).skyscraperConnecting ∘ₗ
    (ULift.moduleEquiv : ULift ℂ ≃ₗ[ℂ] ℂ).symm.toLinearMap

open Classical in
/-- The point-twist obstruction is the skyscraper connecting map of the point-twist short exact
sequence, after lifting the scalar to the coefficient universe. -/
theorem pointTwistConnecting_def :
    pointTwistConnecting D x =
      (ShortComplex.shortExact_of_iso (pointTwistSequenceIso D x)
          (pointTwistSequence_shortExact D x)).skyscraperConnecting ∘ₗ
        (ULift.moduleEquiv : ULift ℂ ≃ₗ[ℂ] ℂ).symm.toLinearMap := (rfl)

/-- A scalar is realized as the new coefficient of a global section if and only if its
point-twist obstruction vanishes. -/
theorem exact_pointTwist_coefficient_connecting :
    Function.Exact (pointTwistGlobalCoefficient D x) (pointTwistConnecting D x) := by
  classical
  rw [pointTwistGlobalCoefficient_eq_comp, pointTwistConnecting, LinearEquiv.conj_exact_iff_exact]
  exact (displayedPointTwist_shortExact D x).exact_skyscraperConnecting

/-- The kernel of `H¹(O(D)) → H¹(O(D+x))` consists exactly of the coefficient obstructions. -/
theorem exact_pointTwist_connecting_cohomologyMap :
    Function.Exact (pointTwistConnecting D x) (pointTwistCohomologyMap D x 1) := by
  classical
  rw [pointTwistConnecting, LinearEquiv.precomp_exact_iff_exact]
  exact (displayedPointTwist_shortExact D x).exact_skyscraperConnecting_cechCohomology_map

/-- The point-twist sequence ends at `H¹(O(D+x))`: the coefficient skyscraper has vanishing
positive Čech cohomology. -/
theorem pointTwistCohomologyMap_one_surjective :
    Function.Surjective (pointTwistCohomologyMap D x 1) := by
  classical
  exact (displayedPointTwist_shortExact D x).cechCohomology_map_one_surjective

/-- Finiteness of the first divisor cohomology is unchanged by adding a point. This does not
assert finiteness for any initial divisor. -/
theorem finiteDimensional_divisorCechCohomology_one_add_point_iff :
    FiniteDimensional ℂ (divisorCechCohomology (D + WeilDivisor.ofPoint x) 1) ↔
      FiniteDimensional ℂ (divisorCechCohomology D 1) := by
  classical
  exact (displayedPointTwist_shortExact D x).finiteDimensional_cechCohomology_one_iff

/-- **Finiteness of `H¹(X, 𝒪(D))` does not depend on `D`.** No finiteness is asserted for any
divisor. -/
theorem finiteDimensional_divisorCechCohomology_one_iff (D E : WeilDivisor X) :
    FiniteDimensional ℂ (divisorCechCohomology D 1) ↔
      FiniteDimensional ℂ (divisorCechCohomology E 1) := by
  suffices h : ∀ D : WeilDivisor X, FiniteDimensional ℂ (divisorCechCohomology D 1) ↔
      FiniteDimensional ℂ (divisorCechCohomology (0 : WeilDivisor X) 1) from (h D).trans (h E).symm
  exact WeilDivisor.induction_add_ofPoint Iff.rfl fun D x ↦ by
    rw [finiteDimensional_divisorCechCohomology_one_add_point_iff]

/-- On a compact Hausdorff Riemann surface, `H¹(X, 𝒪(D))` is finite-dimensional for every
divisor `D`, since `H¹(X, 𝒪)` is. -/
instance finiteDimensional_divisorCechCohomology_one (D : WeilDivisor X) :
    FiniteDimensional ℂ (divisorCechCohomology D 1) :=
  (finiteDimensional_divisorCechCohomology_one_iff D 0).mpr
    ((finiteDimensional_divisorCechCohomology_zero_iff 1).mpr inferInstance)

/-- The point-twist step of the Euler characteristic calculation: on a compact connected
Riemann surface, adding a point raises `h⁰ - h¹` by one. -/
theorem finrank_pointTwist_euler_characteristic [ConnectedSpace X] :
    (Module.finrank ℂ ((divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology (D + WeilDivisor.ofPoint x) 1) =
      (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology D 1) + 1 := by
  classical
  rw [(displayedPointTwist_shortExact D x).finrank_euler_characteristic,
    show Module.finrank ℂ (ModuleCat.of ℂ (ULift ℂ)) = 1 from
      finrank_ulift.trans (Module.finrank_self ℂ), Nat.cast_one]

end TauCeti.RiemannSurface
