/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.SecondCohomology
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.EulerClass
import TauCeti.AlgebraicTopology.Singular.MappingTorus.FirstCohomology
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# The second cohomology of the smooth mapping torus of a surface

Let `φ` be an orientation-preserving diffeomorphism of a closed connected oriented surface `M`
with `det (1 - φ_*) ≠ 0` on `H₁(M; ℤ)`, so that its smooth mapping torus `Y_φ` has `b₁(Y_φ) = 1`,
and let `ι : M → Y_φ`, `x ↦ [0, x]`, be the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberInclusion`). This file shows that a class of `H²(Y_φ)` is
determined modulo torsion by its pairing with the fibre class `ι_*[M]`, and applies this to the
Euler class of the vertical bundle `V = ker dp`.

**Classes of finite order.** For every coefficient module `N`, a class of `H²(Y_φ; N)` pairing to
zero with `ι_*[M]` has finite order
(`TauCeti.SmoothMappingTorus.isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero`).
This is `TauCeti.MappingTorus.isOfFinAddOrder_of_evalFundamentalClass_eq_zero` for the topological
mapping torus `T_(φ⁻¹)` of the inverse, carried to `Y_φ` by the homeomorphism
`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`, which sends the fibre inclusion of `Y_φ` to
that of `T_(φ⁻¹)`. Its hypotheses hold for `φ⁻¹`: it preserves the fundamental class of `M`, as
every orientation-preserving diffeomorphism does
(`Diffeomorph.mapFundamentalClass_toHomologicalOrientation`), and `det (1 - (φ⁻¹)_*) ≠ 0`
(`TauCeti.MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero_iff`).

**The fibre class.** Dually, every class of `H₂(Y_φ; ℤ)` is an integer multiple of the fibre class
`ι_*[M]_ℤ`, the image of the integral fundamental class of `M`
(`TauCeti.SmoothMappingTorus.`
`exists_eq_zsmul_singularHomologyMap_fiberInclusion_intFundamentalClass`),
by `TauCeti.MappingTorus.exists_eq_zsmul_mapFundamentalClass_incl` for `T_(φ⁻¹)` and the change of
chain coefficients from `ULift ℤ` to `ℤ` (`TauCeti.uliftIntHomologyIso`). So a homomorphism on
`H₂(Y_φ; ℤ)`, such as the periods of a closed two-form, is determined by its value on the fibre
class.

**The Euler class of the vertical bundle.** The Euler class `e(V)` of the vertical bundle, with
the orientation induced by that of `M` (`TauCeti.SmoothMappingTorus.verticalOrientation`), pairs
to the Euler characteristic `χ(M)` with the fibre class
(`TauCeti.SmoothMappingTorus.evalFundamentalClass_mk_eulerClass_verticalOrientation`). So for
every class `v` of `H²(Y_φ)` with `ULift ℤ` values, where Euler classes live, pairing to one
with the fibre class, `e(V) - χ(M) v` has finite order
(`TauCeti.SmoothMappingTorus.isOfFinAddOrder_eulerClass_verticalOrientation_sub_eulerChar_smul`):
modulo torsion, `e(V) = (2 - 2g) v` for a surface of genus `g`. For an almost complex structure
on the symplectic suspension `(ℝ / ℤ) × Y_φ` preserving `V` and sending `∂_s` to the suspension
vector field, the anticanonical line is `V`, so its canonical class `κ` is `-e(V)` pulled back
from `Y_φ`, and this gives `κ = (2g - 2) v` modulo torsion, the form in which the chamber
arithmetic of the suspension (`TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber`) takes
the canonical class. Neither the identification of the canonical class with `-e(V)` nor the
change of value coefficients from `ULift ℤ` to the `ℤ` of that chamber arithmetic is made here.

## Main results

* `TauCeti.SmoothMappingTorus.isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero`: a
  class of `H²(Y_φ; N)` pairing to zero with the fibre class has finite order.
* `TauCeti.SmoothMappingTorus.isOfFinAddOrder_iff_evalFundamentalClass_fiberInclusion_eq_zero`: for
  torsion-free `N`, such as `ℤ`, these are exactly the classes of finite order.
* `TauCeti.SmoothMappingTorus.`
  `exists_eq_zsmul_singularHomologyMap_fiberInclusion_intFundamentalClass`: every class of
  `H₂(Y_φ; ℤ)` is an integer multiple of the fibre class `ι_*[M]_ℤ`.
* `TauCeti.SmoothMappingTorus.isOfFinAddOrder_eulerClass_verticalOrientation_sub_eulerChar_smul`:
  if `⟨v, ι_*[M]⟩ = 1`, then `e(V) - χ(M) v` has finite order.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.48 (the Wang sequence of a mapping torus).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), Corollary 11.12 (the Euler number of the tangent bundle).
* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open Manifold.Orientation

variable {X M : Type} [NormedAddCommGroup X] [TopologicalSpace M] [ChartedSpace X M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [Module.Free ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
  [Module.Finite ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]

section NormedSpace

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [IsManifold 𝓘(ℝ, X) ∞ M]
  {φ : M ≃ₘ⟮𝓘(ℝ, X), 𝓘(ℝ, X)⟯ M} {o : Manifold.Orientation 𝓘(ℝ, X) M (Fin 2)}
  (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hX : finrank ℝ X = 2)
  (hdet : (LinearMap.id - (homologyMap (MappingTorus.monodromyChainMap φ.toHomeomorph
    (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)

include hφ hdet

/-- **Classes vanishing on the fibre class have finite order.** Let `φ` be an
orientation-preserving diffeomorphism of a closed connected oriented surface `M` with
`det (1 - φ_*) ≠ 0` on `H₁(M; ℤ)`. For every coefficient module `N`, a class of `H²(Y_φ; N)` on the
smooth mapping torus that pairs to zero with the fibre class `ι_*[M]` has finite order. -/
theorem isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero {N : ModuleCat.{0} ℤ}
    {w : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      N 2}
    (hw : (o.toHomologicalOrientation hX).evalFundamentalClass hX N (fiberInclusion φ) w = 0) :
    IsOfFinAddOrder w := by
  set h := homeomorphMappingTorus φ
  -- The topological mapping torus `T_(φ⁻¹)` homeomorphic to `Y_φ` has monodromy `φ⁻¹`, which
  -- preserves the fundamental class of `M` and has `det (1 - (φ⁻¹)_*) ≠ 0`.
  have hψ := φ.symm.mapFundamentalClass_toHomologicalOrientation hX hX o o (by simp)
    fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp)
  rw [Diffeomorph.symm_toHomeomorph] at hψ
  have hdet' := (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero_iff
    φ.toHomeomorph 1).2 hdet
  -- The pullback of `w` to `T_(φ⁻¹)` pairs to zero with the fibre class there, so it has finite
  -- order, and so has `w`, its pullback along `h`.
  have hincl : h.symm.toContinuousMap.comp (MappingTorus.incl φ.toHomeomorph.symm) =
      fiberInclusion φ := by
    rw [← homeomorphMappingTorus_comp_fiberInclusion, ← ContinuousMap.comp_assoc]
    -- The bundled map `⟨h, h.continuous⟩` is `h.toContinuousMap` by definition.
    exact (congrArg (ContinuousMap.comp · (fiberInclusion φ)) h.symm_comp_toContinuousMap).trans
      (ContinuousMap.id_comp _)
  have hw' := MappingTorus.isOfFinAddOrder_of_evalFundamentalClass_eq_zero _ _ hX hψ hdet'
    (w := TopCat.singularCohomologyMap (TopCat.ofHom h.symm.toContinuousMap) 2 w) (by
      rwa [← HomologicalOrientation.evalFundamentalClass_comp, hincl])
  set e := h.symm.toHomotopyEquiv.singularCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ N 2
  rw [← e.hom_inv_id_apply w]
  exact e.inv.hom.toAddMonoidHom.isOfFinAddOrder <| by
    rwa [ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom]

/-- **The torsion of the second cohomology of the smooth mapping torus of a surface.** Let `φ` be
an orientation-preserving diffeomorphism of a closed connected oriented surface `M` with
`det (1 - φ_*) ≠ 0` on `H₁(M; ℤ)`. For a torsion-free coefficient module `N`, such as `ℤ`, a class
of `H²(Y_φ; N)` has finite order exactly when it pairs to zero with the fibre class `ι_*[M]`. -/
theorem isOfFinAddOrder_iff_evalFundamentalClass_fiberInclusion_eq_zero (N : ModuleCat.{0} ℤ)
    [IsAddTorsionFree N]
    (w : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      N 2) :
    IsOfFinAddOrder w ↔
      (o.toHomologicalOrientation hX).evalFundamentalClass hX N (fiberInclusion φ) w = 0 :=
  ⟨fun hw ↦ ((o.toHomologicalOrientation hX).evalFundamentalClass hX N
      (fiberInclusion φ)).toAddMonoidHom.isOfFinAddOrder hw |>.eq_zero',
    isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero hφ hX hdet⟩

/-- **The fibre class generates the second homology of the smooth mapping torus of a surface.** Let
`φ` be an orientation-preserving diffeomorphism of a closed connected oriented surface `M` with
`det (1 - φ_*) ≠ 0` on `H₁(M; ℤ)`. Every class of `H₂(Y_φ; ℤ)` is an integer multiple of the fibre
class `ι_*[M]_ℤ`, the image of the integral fundamental class of `M` under the inclusion of the
fibre. -/
theorem exists_eq_zsmul_singularHomologyMap_fiberInclusion_intFundamentalClass
    (a : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 2) :
    ∃ d : ℤ, a = d • ContinuousMap.singularHomologyMap ℤ 2 (fiberInclusion φ)
      ((o.toHomologicalOrientation hX).intFundamentalClass hX) := by
  set h := homeomorphMappingTorus φ
  have hψ := φ.symm.mapFundamentalClass_toHomologicalOrientation hX hX o o (by simp)
    fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp)
  rw [Diffeomorph.symm_toHomeomorph] at hψ
  have hdet' := (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero_iff
    φ.toHomeomorph 1).2 hdet
  have hinj := MappingTorus.injective_id_sub_homologyMap_monodromyChainMap_ulift
    φ.toHomeomorph.symm hdet'
  obtain ⟨d, hd⟩ := MappingTorus.exists_eq_zsmul_mapFundamentalClass_incl hψ hinj
    ((uliftIntHomologyIso (TopCat.of (MappingTorus φ.toHomeomorph.symm)) 2).inv.hom
      (ContinuousMap.singularHomologyMap ℤ 2 h.toContinuousMap a))
  refine ⟨d, (h.toHomotopyEquiv.bijective_singularHomologyMap ℤ 2).1 ?_⟩
  have h1 : ContinuousMap.singularHomologyMap ℤ 2 h.toContinuousMap a =
      (uliftIntHomologyIso (TopCat.of (MappingTorus φ.toHomeomorph.symm)) 2).hom.hom
        (d • (o.toHomologicalOrientation hX).mapFundamentalClass hX
          (MappingTorus.incl φ.toHomeomorph.symm)) := by
    rw [← hd]
    exact (ConcreteCategory.congr_hom
      (uliftIntHomologyIso (TopCat.of (MappingTorus φ.toHomeomorph.symm)) 2).inv_hom_id _).symm
  have h2 : (uliftIntHomologyIso (TopCat.of (MappingTorus φ.toHomeomorph.symm)) 2).hom.hom
      ((o.toHomologicalOrientation hX).mapFundamentalClass hX
        (MappingTorus.incl φ.toHomeomorph.symm)) =
      ContinuousMap.singularHomologyMap ℤ 2 h.toContinuousMap
        (ContinuousMap.singularHomologyMap ℤ 2 (fiberInclusion φ)
          ((o.toHomologicalOrientation hX).intFundamentalClass hX)) := by
    rw [uliftIntHomologyIso_hom]
    refine ((o.toHomologicalOrientation hX).map_uliftIntIso_mapFundamentalClass hX
      (MappingTorus.incl φ.toHomeomorph.symm)).trans ?_
    rw [← ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
      ← homeomorphMappingTorus_comp_fiberInclusion]
    exact ContinuousMap.singularHomologyMap_comp _ _ _
  rw [map_zsmul]
  exact h1.trans ((map_zsmul _ d _).trans (congrArg (d • ·) h2))

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [IsManifold 𝓘(ℝ, X) ∞ M]
  {φ : M ≃ₘ⟮𝓘(ℝ, X), 𝓘(ℝ, X)⟯ M} {o : Manifold.Orientation 𝓘(ℝ, X) M (Fin 2)}
  (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hX : finrank ℝ X = 2)
  (hdet : (LinearMap.id - (homologyMap (MappingTorus.monodromyChainMap φ.toHomeomorph
    (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)

include hφ hdet

/-- **The Euler class of the vertical bundle modulo torsion.** Let `φ` be an orientation-preserving
diffeomorphism of a closed connected oriented surface `M` with `det (1 - φ_*) ≠ 0` on `H₁(M; ℤ)`,
and let `v`, a class of the second cohomology of `Y_φ` with `ULift ℤ` values, where Euler classes
live, pair to one with the fibre class `ι_*[M]`. Then the Euler class `e(V)` of
the vertical bundle of the smooth mapping torus, with its vertical orientation, differs from
`χ(M) v` by an element of finite order. For a surface of genus `g` this is `e(V) = (2 - 2g) v`
modulo torsion. -/
theorem isOfFinAddOrder_eulerClass_verticalOrientation_sub_eulerChar_smul
    {v : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hv : ((o.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
      (fiberInclusion φ) v).down = 1) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) M
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    IsOfFinAddOrder ((verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, hX]) -
      eulerChar M • v) := by
  have := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) M
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  refine isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero hφ hX hdet ?_
  -- The fibre inclusion `fiberInclusion φ` is the map `x ↦ [0, x]` of the Euler number formula.
  have hincl : fiberInclusion φ = ⟨mk φ 0, (contMDiff_mk φ 0).continuous⟩ :=
    ContinuousMap.ext fiberInclusion_apply
  have he : ((o.toHomologicalOrientation hX).evalFundamentalClass hX
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (fiberInclusion φ)
      ((verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, hX]))).down = eulerChar M := by
    rw [hincl]
    exact evalFundamentalClass_mk_eulerClass_verticalOrientation hφ hX 0
  ext
  simp [he, hv]

end InnerProductSpace

end TauCeti.SmoothMappingTorus
