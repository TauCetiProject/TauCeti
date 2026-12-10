/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.BaseCircle
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.FirstCohomology
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.LinearAlgebra.Determinant.IdSub

/-!
# The integral class of the time form of a mapping torus

Let `φ` be a diffeomorphism of a manifold `M` and `Y_φ` its smooth mapping torus, with closed time
form `dt` and time period homomorphism `N : H₁(Y_φ; ℤ) → ℤ`, `N(h) = ∫_h dt`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom`). This file compares `N` with the Wang sequence of
`Y_φ` and defines the integral cohomology class of `dt`. Through the homeomorphism of `Y_φ` with
the topological mapping torus of `φ⁻¹` (`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`), the
inclusion of the fibre induces on singular homology the map of the fibre-inclusion chain map
(`TauCeti.SmoothMappingTorus.singularHomologyMap_homeomorphMappingTorus_fiberInclusion`).
By the Wang sequence, the kernel of the map `H_m(M; k) → H_m(Y_φ; k)` induced by the inclusion of
the fibre is the image of `1 - φ_*`
(`TauCeti.SmoothMappingTorus.ker_singularHomologyMap_fiberInclusion`). So the inclusion of the
fibre induces an injective map from the coinvariants `H_m(M; k) ⧸ (1 - φ_*)` of the monodromy
(`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`,
`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`), whose image has time period zero
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_fiberCoinvariantsMap`).

**The time period is minus the Wang class.** Through the homeomorphism of `Y_φ` with the
topological mapping torus of `φ⁻¹` (`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`), the Wang
class `ε ∘ δ : H₁(Y_φ; ℤ) → ℤ` (`TauCeti.MappingTorus.wangClass`) is `-N`
(`TauCeti.SmoothMappingTorus.wangClass_singularHomologyMap_homeomorphMappingTorus`), since the
Wang class of the circle is `-1` on the circuit class
(`TauCeti.MappingTorus.circleWangClass_hom_fundamentalClass`). Both factor through the projection
to the circle `ℝ / ℤ`: `N` as the winding number of the image class
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_firstHomologyAddEquiv`), the Wang class as the
Wang class of the circle
(`TauCeti.MappingTorus.wangClass_eq_singularHomologyMap_proj_comp_circleWangClass`). Hence, for a
path-connected fibre:

* `N` is surjective (`TauCeti.SmoothMappingTorus.intTimePeriodHom_surjective`), because the Wang
  connecting morphism `H₁(Y_φ) → H₀(M) ≅ ℤ` is;
* a class has time period `0` exactly when it comes from the fibre
  (`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`), because the kernel of the
  Wang connecting morphism is the image of the fibre and the augmentation `H₀(M) → ℤ` is injective;
* so `N` is injective exactly when `1 - φ_*` maps onto `H₁(M; ℤ)`, the image of the fibre being
  that of the coinvariants of the monodromy
  (`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_range_eq_top`); when `H₁(M; ℤ)` is
  free of finite rank, this means `det (1 - φ_*) = ±1`
  (`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), and then `N` is an
  isomorphism `H₁(Y_φ; ℤ) ≅ ℤ`;
* if moreover `H₁(M; ℤ)` is free of finite rank and `det (1 - φ_*) ≠ 0` on it, so that
  `b₁(Y_φ) = 1`, the kernel of `N` is exactly the torsion of `H₁(Y_φ; ℤ)`
  (`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff`), by the computation of the kernel of
  the Wang connecting morphism (`TauCeti.MappingTorus.ker_wangδ_zero_eq_torsion`). So `N`
  identifies `H₁(Y_φ; ℤ)` modulo torsion with `ℤ`: for a class `g` of time period one, every
  class `c` differs from `N(c) • g` by an element of finite order
  (`TauCeti.SmoothMappingTorus.isOfFinAddOrder_sub_intTimePeriodHom_zsmul`). In particular the
  class of the closed orbit through a point of period `d` is `d • g` modulo torsion
  (`TauCeti.SmoothMappingTorus.isOfFinAddOrder_closedOrbitHomologyClass_sub_zsmul`): when
  `b₁(Y_φ) = 1`, the real period of a closed orbit is its divisibility in homology modulo torsion,
  while the torsion part of its class is not determined by the period.

**The class of `dt`.** Since `H₀(Y_φ; ℤ)` is free, the Kronecker map identifies `H¹(Y_φ; ℤ)` with
`Hom(H₁(Y_φ; ℤ), ℤ)` (`TopCat.singularKroneckerEquivOne`), and the **time class**
`[dt] ∈ H¹(Y_φ; ℤ)` (`TauCeti.SmoothMappingTorus.timeClass`) is the class corresponding to `N`: its
pairing with a class is that class's period of `dt`
(`TauCeti.SmoothMappingTorus.intCast_singularKronecker_timeClass`). It is the integral class of the
closed form `dt`, defined for every mapping torus, and it is the pullback `proj^* θ` of the angular
class `θ = [ds]` of the circle (`AddCircle.angularClass`) along the projection `Y_φ → ℝ / ℤ`
(`TauCeti.SmoothMappingTorus.singularCohomologyMap_proj_angularClass`). When `b₁(Y_φ) = 1` it
generates `H¹(Y_φ; ℤ) ≅ ℤ`: every class is a unique integer multiple of `[dt]`
(`TauCeti.SmoothMappingTorus.exists_eq_zsmul_timeClass`,
`TauCeti.SmoothMappingTorus.zsmul_timeClass_eq_zero_iff`). So for a surface diffeomorphism with
`b₁(Y_φ) = 1`, the class `a` in the generator `θ_p ⌣ pr₂^* a` of `H²((ℝ / pℤ)_s × Y_φ; ℤ)` modulo
torsion can be taken to be `[dt]`, the integral class of the time form. Here `θ_p = [ds]` is the
angular class of `ℝ / pℤ` (`AddCircle.angularClass p`), and the basis `pr₂^* v`, `θ_p ⌣ pr₂^* a` is
the one of `TauCeti.AlgebraicTopology.Singular.MappingTorus.CircleProduct`, read through
`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`.

## Main definitions

* `TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`: the map `H_m(M; k) ⧸ (1 - φ_*) → H_m(Y_φ; k)`
  induced by the inclusion of the fibre.
* `TauCeti.SmoothMappingTorus.timeClass`: the integral class `[dt] ∈ H¹(Y_φ; ℤ)`.

## Main results

* `TauCeti.SmoothMappingTorus.ker_singularHomologyMap_fiberInclusion`: the kernel of the inclusion
  of the fibre on homology is the image of `1 - φ_*`.
* `TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`: the coinvariants of the monodromy
  inject into the homology of the mapping torus.
* `TauCeti.SmoothMappingTorus.wangClass_singularHomologyMap_homeomorphMappingTorus`: the Wang class
  is minus the time period.
* `TauCeti.SmoothMappingTorus.intTimePeriodHom_surjective`: for a path-connected fibre the time
  period is onto `ℤ`.
* `TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`: for a path-connected fibre,
  a class has time period zero exactly when it comes from the fibre.
* `TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_range_eq_top`,
  `TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`: for a path-connected
  fibre, the time period is injective exactly when `1 - φ_*` is onto, which for `H₁(M; ℤ)` free of
  finite rank means `det (1 - φ_*) = ±1`.
* `TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff`: when `b₁(Y_φ) = 1`, a class has time
  period zero exactly when it has finite order.
* `TauCeti.SmoothMappingTorus.singularCohomologyMap_proj_angularClass`: `[dt] = proj^* θ`.
* `TauCeti.SmoothMappingTorus.exists_eq_zsmul_timeClass`,
  `TauCeti.SmoothMappingTorus.zsmul_timeClass_eq_zero_iff`: when `b₁(Y_φ) = 1`, `[dt]` generates
  `H¹(Y_φ; ℤ) ≅ ℤ`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2, Example 2.48 (the Wang sequence of a mapping
  torus), and Section 3.1, Theorem 3.2 (the universal coefficient theorem).
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and
  Seiberg–Witten invariants of 3-manifolds*, Topology 38 (1999), 861–888, Section 2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti.MappingTorus
open scoped Manifold ContDiff

-- The Kronecker map is stated with the linear structure of `ModuleCat ℤ` as a category of modules
-- over a commutative ring, which instance search would otherwise not find.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SmoothMappingTorus

/-! ### The inclusion of the fibre on singular homology -/

section FiberInclusion

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- Through the homeomorphism of `Y_φ` with the topological mapping torus `T_(φ⁻¹)`, the map
induced on singular homology by the inclusion of the fibre of `Y_φ` is the homology map of the
fibre-inclusion chain map of `T_(φ⁻¹)`. -/
theorem singularHomologyMap_homeomorphMappingTorus_fiberInclusion (k : Type) [Ring k] (m : ℕ)
    (z : ((singularChains k).obj (TopCat.of M)).homology m) :
    ContinuousMap.singularHomologyMap k m
        ⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩
        (ContinuousMap.singularHomologyMap k m (fiberInclusion φ) z) =
      (HomologicalComplex.homologyMap
        (fibreInclusionChainMap φ.toHomeomorph.symm (ModuleCat.of k k)) m).hom z := by
  -- After these rewrites the two sides agree by the closing `rfl` of `rw`:
  -- `ContinuousMap.singularHomologyMap` is by definition (an `abbrev`) the homology map of the
  -- singular chain functor.
  rw [← ContinuousMap.singularHomologyMap_comp, homeomorphMappingTorus_comp_fiberInclusion,
    fibreInclusionChainMap_def]

/-- **The kernel of the inclusion of the fibre.** By the Wang sequence, the kernel of the map
`H_m(M; k) → H_m(Y_φ; k)` induced by the inclusion of the fibre is the image of `1 - φ_*`. -/
theorem ker_singularHomologyMap_fiberInclusion (k : Type) [CommRing k] (m : ℕ) :
    LinearMap.ker (ContinuousMap.singularHomologyMap k m (fiberInclusion φ)) =
      LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap k m ⟨φ, φ.continuous⟩) := by
  set e := homeomorphMappingTorus φ
  have hinj : Function.Injective (ContinuousMap.singularHomologyMap k m ⟨e, e.continuous⟩) :=
    Function.LeftInverse.injective e.singularHomologyMap_symm_apply_apply
  -- through `Y_φ ≃ₜ T_(φ⁻¹)`, the inclusion of the fibre is the fibre inclusion of `T_(φ⁻¹)`
  have hker : LinearMap.ker (ContinuousMap.singularHomologyMap k m (fiberInclusion φ)) =
      LinearMap.ker (HomologicalComplex.homologyMap
        (fibreInclusionChainMap φ.toHomeomorph.symm (ModuleCat.of k k)) m).hom := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker,
      ← singularHomologyMap_homeomorphMappingTorus_fiberInclusion φ k m z,
      ← map_zero (ContinuousMap.singularHomologyMap k m ⟨e, e.continuous⟩), hinj.eq_iff]
  rw [hker, ker_homologyMap_fibreInclusionChainMap, monodromyChainMap_def]
  -- `ContinuousMap.singularHomologyMap` is by definition (an `abbrev`) the homology map of the
  -- singular chain functor, so this is the comparison of the images of `1 - φ_*⁻¹` and `1 - φ_*`.
  exact LinearMap.range_id_sub_eq_of_comp_eq_id
    (LinearMap.ext φ.toHomeomorph.singularHomologyMap_symm_apply_apply)
    (LinearMap.ext φ.toHomeomorph.singularHomologyMap_apply_symm_apply)

/-- The map from the coinvariants `H_m(M; k) ⧸ (1 - φ_*)` of the monodromy to `H_m(Y_φ; k)`
induced by the inclusion of the fibre. It is well defined because the inclusion of the fibre is
homotopic to its composite with `φ`, and it is injective
(`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`). -/
def fiberCoinvariantsMap (k : Type) [CommRing k] (m : ℕ) :
    (((singularChains k).obj (TopCat.of M)).homology m ⧸ LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap k m ⟨φ, φ.continuous⟩)) →ₗ[k]
      ((singularChains k).obj (TopCat.of (SmoothMappingTorus φ))).homology m :=
  Submodule.liftQ _ (ContinuousMap.singularHomologyMap k m (fiberInclusion φ))
    (ker_singularHomologyMap_fiberInclusion φ k m).ge

@[simp]
theorem fiberCoinvariantsMap_mk (k : Type) [CommRing k] (m : ℕ)
    (z : ((singularChains k).obj (TopCat.of M)).homology m) :
    fiberCoinvariantsMap φ k m (Submodule.Quotient.mk z) =
      ContinuousMap.singularHomologyMap k m (fiberInclusion φ) z :=
  (rfl)

/-- **The coinvariants of the monodromy inject into the homology of the mapping torus.** -/
theorem fiberCoinvariantsMap_injective (k : Type) [CommRing k] (m : ℕ) :
    Function.Injective (fiberCoinvariantsMap φ k m) := by
  rw [← LinearMap.ker_eq_bot, fiberCoinvariantsMap]
  exact Submodule.ker_liftQ_eq_bot' _ _ (ker_singularHomologyMap_fiberInclusion φ k m).symm

end FiberInclusion

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### The time period and the Wang class -/

/-- **The time period is a winding number.** The time period of a class of `H₁(Y_φ; ℤ)` is the
winding number of its image under the projection `Y_φ → ℝ / ℤ`. -/
theorem intTimePeriodHom_eq_firstHomologyAddEquiv
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    intTimePeriodHom φ c = AddCircle.firstHomologyAddEquiv 1
      (ContinuousMap.singularHomologyMap ℤ 1 ⟨proj φ, (contMDiff_proj φ).continuous⟩ c) := by
  refine Int.cast_injective (α := ℝ) ?_
  rw [intCast_intTimePeriodHom, timePeriodHom_eq_homologyPeriodHom_singularHomologyMap_proj,
    AddCircle.homologyPeriodHom_timeForm, mul_one]

/-- **The Wang class of a mapping torus is minus its time period.** Through the homeomorphism of
`Y_φ` with the topological mapping torus of `φ⁻¹`, the Wang class `ε ∘ δ : H₁(Y_φ; ℤ) → ℤ` is minus
the time period `N(c) = ∫_c dt`, since the Wang class of the circle is `-1` on the circuit class. -/
theorem wangClass_singularHomologyMap_homeomorphMappingTorus
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (wangClass (ModuleCat.of ℤ ℤ) φ.toHomeomorph.symm).hom
        (ContinuousMap.singularHomologyMap ℤ 1
          ⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩ c) =
      -intTimePeriodHom φ c := by
  -- Both sides factor through the projection to the circle, and the homeomorphism lies over it.
  have hproj : (⟨MappingTorus.proj φ.toHomeomorph.symm, MappingTorus.continuous_proj _⟩ :
        C(MappingTorus φ.toHomeomorph.symm, UnitAddCircle)).comp
        ⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩ =
      ⟨proj φ, (contMDiff_proj φ).continuous⟩ :=
    ContinuousMap.ext (proj_homeomorphMappingTorus φ)
  calc _ = (circleWangClass (ModuleCat.of ℤ ℤ)).hom
        (ContinuousMap.singularHomologyMap ℤ 1 ⟨proj φ, (contMDiff_proj φ).continuous⟩ c) := by
        rw [wangClass_eq_singularHomologyMap_proj_comp_circleWangClass, ← hproj,
          ContinuousMap.singularHomologyMap_comp]
        simp only [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
          ModuleCat.hom_comp]
        -- `rw [LinearMap.comp_apply]` cannot see through the two spellings of `H₁` here.
        exact LinearMap.comp_apply _ _ _
    _ = _ := by rw [circleWangClass_hom_apply, intTimePeriodHom_eq_firstHomologyAddEquiv]

/-- The time period is minus the Wang class, read through the homeomorphism of `Y_φ` with the
topological mapping torus of `φ⁻¹`. -/
theorem intTimePeriodHom_eq_neg_wangClass
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    intTimePeriodHom φ c = -(wangClass (ModuleCat.of ℤ ℤ) φ.toHomeomorph.symm).hom
        (ContinuousMap.singularHomologyMap ℤ 1
          ⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩ c) := by
  rw [wangClass_singularHomologyMap_homeomorphMappingTorus, neg_neg]

/-! ### The integral class of `dt` -/

/-- The time period homomorphism as a morphism `H₁(Y_φ; ℤ) ⟶ ℤ` of `ℤ`-modules. The `ℤ`-module
structure of a homology module is not definitionally the canonical one `AddCommGroup.toIntModule`
of `AddMonoidHom.toIntLinearMap`, so the linear map is `TauCeti.intLinearMapAddEquivAddMonoidHom`,
which accepts any `ℤ`-module structures. -/
private def intTimePeriodModuleHom :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of (SmoothMappingTorus φ)) ⟶ 𝟙_ (ModuleCat.{0} ℤ) :=
  ModuleCat.ofHom (intLinearMapAddEquivAddMonoidHom.symm (intTimePeriodHom φ))

/-- **The integral class of the time form** `[dt] ∈ H¹(Y_φ; ℤ)`: under the universal coefficient
isomorphism `H¹(Y_φ; ℤ) ≃ Hom(H₁(Y_φ; ℤ), ℤ)`, the class of the time period homomorphism, so that
it pairs with each class of `H₁(Y_φ; ℤ)` to its period `∫ dt`
(`TauCeti.SmoothMappingTorus.singularKronecker_timeClass`). -/
def timeClass : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 1 :=
  ((TopCat.of (SmoothMappingTorus φ)).singularKroneckerEquivOne (𝟙_ (ModuleCat.{0} ℤ))).symm
    (intTimePeriodModuleHom φ)

/-- The integral class of `dt` evaluates a class of `H₁(Y_φ; ℤ)` to its time period. -/
@[simp]
theorem singularKronecker_timeClass
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 1 (timeClass φ) c =
      intTimePeriodHom φ c := by
  have h := ((TopCat.of (SmoothMappingTorus φ)).singularKroneckerEquivOne
    (𝟙_ (ModuleCat.{0} ℤ))).apply_symm_apply (intTimePeriodModuleHom φ)
  rw [TopCat.singularKroneckerEquivOne_apply] at h
  -- `intTimePeriodModuleHom φ` evaluates as `intTimePeriodHom φ` by its definition.
  exact congr($h c).trans (intLinearMapAddEquivAddMonoidHom_symm_apply_apply _ c)

/-- **`[dt]` is the integral class of `dt`**: its pairing with a class of `H₁(Y_φ; ℤ)` is the
integral of the closed form `dt` over that class. -/
theorem intCast_singularKronecker_timeClass
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (((TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 1 (timeClass φ) c : ℤ) : ℝ) =
      homologyPeriodHom (timeForm φ).val c := by
  rw [singularKronecker_timeClass, intCast_intTimePeriodHom, timePeriodHom_def]

/-- **The integral class of `dt` is characterized by its periods**: a class of `H¹(Y_φ; ℤ)` is
`[dt]` exactly when it evaluates every class of `H₁(Y_φ; ℤ)` to its time period. -/
theorem eq_timeClass_iff
    (a : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    a = timeClass φ ↔ ∀ c, (TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 1 a c =
      intTimePeriodHom φ c := by
  refine ⟨fun h c ↦ h ▸ singularKronecker_timeClass φ c, fun h ↦ ?_⟩
  exact TopCat.singularCohomology_one_ext _ fun c ↦
    (h c).trans (singularKronecker_timeClass φ c).symm

/-- **`[dt]` is the pullback of the angular class**: the integral class of `dt` is the pullback
`proj^* θ` of the angular class `θ = [ds]` of `ℝ / ℤ` along the projection `Y_φ → ℝ / ℤ`, since
the time period of a class is the winding number of its image. -/
theorem singularCohomologyMap_proj_angularClass :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨proj φ, (contMDiff_proj φ).continuous⟩) 1
      (AddCircle.angularClass 1) = timeClass φ := by
  refine (eq_timeClass_iff φ _).2 fun c ↦ ?_
  rw [TopCat.singularKronecker_naturality]
  -- The composite applied to `c` is the pairing of `θ` with the image of `c` by definition
  -- (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`).
  exact (AddCircle.singularKronecker_angularClass 1
    (ContinuousMap.singularHomologyMap ℤ 1 ⟨proj φ, (contMDiff_proj φ).continuous⟩ c)).trans
      (intTimePeriodHom_eq_firstHomologyAddEquiv φ c).symm

/-! ### The time period modulo torsion -/

/-- **The time period is onto.** For a path-connected fibre, every integer is the time period of a
class of `H₁(Y_φ; ℤ)`: the Wang connecting morphism `H₁(Y_φ) → H₀(M)` and the augmentation
`H₀(M) → ℤ` are onto. -/
theorem intTimePeriodHom_surjective [PathConnectedSpace M] :
    Function.Surjective (intTimePeriodHom φ) := by
  intro n
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective
    (wangδ φ.toHomeomorph.symm (ModuleCat.of ℤ ℤ) 0)).1 inferInstance
    (singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of M) x₀ (-n))
  refine ⟨ContinuousMap.singularHomologyMap ℤ 1
    (homeomorphMappingTorus φ).symm.toContinuousMap x, ?_⟩
  rw [intTimePeriodHom_eq_neg_wangClass]
  -- The period map builds the forward map as a structure literal rather than `toContinuousMap`.
  erw [(homeomorphMappingTorus φ).singularHomologyMap_apply_symm_apply]
  rw [
    wangClass_hom_apply_singularChains, hx,
    TauCeti.singularHomology₀Section_singularHomology₀ε_apply, neg_neg]

/-- For a path-connected fibre, some class of `H₁(Y_φ; ℤ)` pairs to `1` with the integral class of
`dt`: a class of time period one. -/
theorem exists_singularKronecker_timeClass_eq_one [PathConnectedSpace M] :
    ∃ g : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of (SmoothMappingTorus φ)),
      ((TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 1 (timeClass φ)).hom g = 1 :=
  (intTimePeriodHom_surjective φ 1).imp fun g hg ↦ (singularKronecker_timeClass φ g).trans hg

/-- **`[dt]` has infinite order.** For a path-connected fibre, an integer multiple of the integral
class of `dt` vanishes only for the integer zero: it pairs to that integer with a class of time
period one. -/
theorem zsmul_timeClass_eq_zero_iff [PathConnectedSpace M] {n : ℤ} :
    n • timeClass φ = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  obtain ⟨g, hg⟩ := exists_singularKronecker_timeClass_eq_one φ
  -- Pairing `n • [dt] = 0` with the class `g` of time period one gives `n = 0`.
  have hK : ((TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 1 (n • timeClass φ)).hom g =
      0 := by
    rw [h, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  rwa [map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply, hg, smul_eq_mul, mul_one] at hK

/-- **The classes of time period zero come from the fibre.** For a path-connected fibre, a class of
`H₁(Y_φ; ℤ)` has time period zero exactly when it is the image of a class of `H₁(M; ℤ)` under the
inclusion `y ↦ [0, y]` of the fibre: by the Wang sequence, the image of the fibre is the kernel of
the Wang connecting morphism `H₁(Y_φ) → H₀(M)`, and the Wang class is minus the time period. -/
theorem intTimePeriodHom_eq_zero_iff_mem_range [PathConnectedSpace M]
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    intTimePeriodHom φ c = 0 ↔
      c ∈ Set.range (ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)) := by
  set e := homeomorphMappingTorus φ
  have hincl := singularHomologyMap_homeomorphMappingTorus_fiberInclusion φ ℤ 1
  have hinj : Function.Injective (ContinuousMap.singularHomologyMap ℤ 1 ⟨e, e.continuous⟩) :=
    Function.LeftInverse.injective e.singularHomologyMap_symm_apply_apply
  set x := ContinuousMap.singularHomologyMap ℤ 1 ⟨e, e.continuous⟩ c
  rw [intTimePeriodHom_eq_neg_wangClass, neg_eq_zero]
  -- `wangClass_hom_eq_zero_iff` states its source through `singularHomologyFunctor`, so it is
  -- applied by unification rather than by `rw`.
  refine (wangClass_hom_eq_zero_iff φ.toHomeomorph.symm (ModuleCat.of ℤ ℤ) x).trans ?_
  rw [← LinearMap.mem_ker, ← range_homologyMap_fibreInclusionChainMap]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, hinj ((hincl z).trans hz)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (hincl z).symm⟩

variable {φ} in
/-- The classes of `H₁(Y_φ; ℤ)` coming from the coinvariants of the monodromy through the
inclusion of the fibre have integral time period `0`. -/
@[simp]
theorem intTimePeriodHom_fiberCoinvariantsMap
    (c : ((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) :
    intTimePeriodHom φ (fiberCoinvariantsMap φ ℤ 1 c) = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | H z => rw [fiberCoinvariantsMap_mk, intTimePeriodHom_singularHomologyMap_fiberInclusion]

/-- **The time period is injective exactly when the monodromy has no coinvariants.** For a
path-connected fibre, `N : H₁(Y_φ; ℤ) → ℤ` is injective if and only if `1 - φ_*` maps onto
`H₁(M; ℤ)`: the kernel of `N` is the image of the fibre, which is the image of the coinvariants
`H₁(M; ℤ) ⧸ (1 - φ_*)` under an injective map. -/
theorem intTimePeriodHom_injective_iff_range_eq_top [PathConnectedSpace M] :
    Function.Injective (intTimePeriodHom φ) ↔
      LinearMap.range (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩) =
        ⊤ := by
  rw [LinearMap.range_eq_top]
  constructor
  · -- A coinvariant class maps to a class of time period zero, hence to zero.
    refine fun hinj z ↦ LinearMap.mem_range.1 <| (Submodule.Quotient.mk_eq_zero _).1 <|
      fiberCoinvariantsMap_injective φ ℤ 1 <| hinj ?_
    rw [intTimePeriodHom_fiberCoinvariantsMap, map_zero, map_zero]
  · -- A class of time period zero comes from the fibre, so from the zero coinvariant class.
    refine fun hsurj ↦ (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    obtain ⟨z, rfl⟩ := (intTimePeriodHom_eq_zero_iff_mem_range φ c).1 hc
    rw [← fiberCoinvariantsMap_mk,
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2 (hsurj z)), map_zero]

/-- **The time period is injective exactly when `det (1 - φ_*) = ±1`.** For a path-connected fibre
with `H₁(M; ℤ)` free of finite rank, `N : H₁(Y_φ; ℤ) → ℤ` is injective, so an isomorphism onto `ℤ`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_surjective`), if and only if `det (1 - φ_*)` is a unit
of `ℤ`. This is the case `b₁(Y_φ) = 1` with `H₁(Y_φ; ℤ)` torsion-free. -/
theorem intTimePeriodHom_injective_iff_isUnit_det [PathConnectedSpace M]
    [Module.Free ℤ (((singularChains ℤ).obj (TopCat.of M)).homology 1)]
    [Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of M)).homology 1)] :
    Function.Injective (intTimePeriodHom φ) ↔
      IsUnit (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩).det := by
  rw [intTimePeriodHom_injective_iff_range_eq_top, LinearMap.range_eq_top,
    ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  exact ⟨OrzechProperty.bijective_of_surjective_endomorphism _, Function.Bijective.surjective⟩

variable [PathConnectedSpace M]
  [Module.Free ℤ (((singularChains ℤ).obj (TopCat.of M)).homology 1)]
  [Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of M)).homology 1)]

/-- **The kernel of the time period is the torsion.** Let the fibre `M` be path-connected with
`H₁(M; ℤ)` free of finite rank, and let `det (1 - φ_*) ≠ 0` on it, so that `b₁(Y_φ) = 1`. Then a
class of `H₁(Y_φ; ℤ)` has time period `∫ dt` zero exactly when it has finite order. -/
theorem intTimePeriodHom_eq_zero_iff
    (hdet : (LinearMap.id -
      (HomologicalComplex.homologyMap
        (monodromyChainMap φ.toHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    intTimePeriodHom φ c = 0 ↔ IsOfFinAddOrder c := by
  set x := ContinuousMap.singularHomologyMap ℤ 1
    ⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩ c
  -- The kernel of the Wang connecting morphism is the torsion of `H₁(T_{φ⁻¹})`.
  have hker := SetLike.ext_iff.1 (ker_wangδ_zero_eq_torsion φ.toHomeomorph.symm
    ((det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero_iff φ.toHomeomorph 1).2 hdet)) x
  rw [LinearMap.mem_ker] at hker
  rw [intTimePeriodHom_eq_neg_wangClass, neg_eq_zero]
  -- `x` lies in the homology of `singularChains ℤ`, the source of `wangClass` only definitionally,
  -- so the lemma is applied by unification rather than by `rw`.
  refine (wangClass_hom_eq_zero_iff φ.toHomeomorph.symm (ModuleCat.of ℤ ℤ) x).trans ?_
  rw [hker, ← Submodule.mem_toAddSubgroup]
  -- The torsion submodule for the module structure of `ModuleCat ℤ` is the group torsion; the two
  -- `ℤ`-module structures agree because `Module ℤ` is a subsingleton.
  rw [show (Submodule.torsion ℤ (((singularChains ℤ).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm))).homology 1)).toAddSubgroup =
      AddCommGroup.torsion _ by
        convert Submodule.torsion_int
        exact Subsingleton.elim _ _, AddCommGroup.mem_torsion]
  exact (homeomorphMappingTorus φ).isOfFinAddOrder_singularHomologyMap_iff

/-- **`H₁(Y_φ; ℤ)` modulo torsion is generated by a class of time period one.** When
`b₁(Y_φ) = 1`, for a class `g` with `∫_g dt = 1`, every class `c` differs from `N(c) • g` by an
element of finite order, where `N(c) = ∫_c dt`. -/
theorem isOfFinAddOrder_sub_intTimePeriodHom_zsmul
    (hdet : (LinearMap.id -
      (HomologicalComplex.homologyMap
        (monodromyChainMap φ.toHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : intTimePeriodHom φ g = 1)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    IsOfFinAddOrder (c - intTimePeriodHom φ c • g) := by
  rw [← intTimePeriodHom_eq_zero_iff φ hdet, map_sub, map_zsmul, hg, smul_eq_mul, mul_one, sub_self]

/-- **Closed orbits modulo torsion.** When `b₁(Y_φ) = 1`, the class of the closed orbit through a
point of period `d` is `d • g` modulo torsion, for every class `g` of time period one. -/
theorem isOfFinAddOrder_closedOrbitHomologyClass_sub_zsmul
    (hdet : (LinearMap.id -
      (HomologicalComplex.homologyMap
        (monodromyChainMap φ.toHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : intTimePeriodHom φ g = 1) {d : ℕ} {x : M} (hx : Function.IsPeriodicPt φ d x) :
    IsOfFinAddOrder (closedOrbitHomologyClass hx - (d : ℤ) • g) := by
  simpa [intTimePeriodHom_closedOrbitHomologyClass] using
    isOfFinAddOrder_sub_intTimePeriodHom_zsmul φ hdet hg (closedOrbitHomologyClass hx)

/-- **`[dt]` generates `H¹(Y_φ; ℤ)`.** Let the fibre `M` be path-connected with `H₁(M; ℤ)` free of
finite rank, and let `det (1 - φ_*) ≠ 0` on it, so that `b₁(Y_φ) = 1`. Then every class of
`H¹(Y_φ; ℤ)` is an integer multiple of the integral class of `dt`; the integer is unique by
`TauCeti.SmoothMappingTorus.zsmul_timeClass_eq_zero_iff`. -/
theorem exists_eq_zsmul_timeClass
    (hdet : (LinearMap.id -
      (HomologicalComplex.homologyMap
        (monodromyChainMap φ.toHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    (a : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    ∃ n : ℤ, a = n • timeClass φ := by
  obtain ⟨g, hg⟩ := exists_singularKronecker_timeClass_eq_one φ
  set f := ((TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 1 a).hom
  refine ⟨f g, TopCat.singularCohomology_one_ext _ fun c ↦ ?_⟩
  rw [map_zsmul]
  -- The pairings are evaluated through `ConcreteCategory.hom`, which is `ModuleCat.Hom.hom`.
  change f c = ModuleCat.Hom.hom
    ((f g : ℤ) • (TopCat.of (SmoothMappingTorus φ)).singularKronecker ℤ 1 (timeClass φ)) c
  -- The pairing with `a` kills the torsion class `c - N(c) • g`, so it sends `c` to `N(c) f(g)`.
  have htor : IsOfFinAddOrder (c - intTimePeriodHom φ c • g) :=
    isOfFinAddOrder_sub_intTimePeriodHom_zsmul φ hdet
      ((singularKronecker_timeClass φ g).symm.trans hg) c
  have hc : f (c - intTimePeriodHom φ c • g) = 0 :=
    IsOfFinAddOrder.eq_zero' (G := ℤ) (f.toAddMonoidHom.isOfFinAddOrder htor)
  rw [map_sub, map_zsmul, sub_eq_zero, smul_eq_mul] at hc
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, hc, smul_eq_mul, mul_comm]
  exact congrArg _ (singularKronecker_timeClass φ c).symm

end TauCeti.SmoothMappingTorus
