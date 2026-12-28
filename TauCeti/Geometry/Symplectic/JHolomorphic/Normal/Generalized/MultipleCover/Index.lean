/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ChernNumber
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Index
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Naturality
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.MultipleCover

/-!
# The index of the normal operator of a multiple cover

Let `v : S → N` be a nonconstant closed connected pseudoholomorphic curve in a Hausdorff
`σ`-compact almost complex manifold of real dimension `2m`, critical points allowed, and
`φ : T → S` a finite holomorphic map of degree `d` and ramification degree `R` from a closed
connected Riemann surface. The normal Cauchy–Riemann operators of the multiple cover `v ∘ φ` and
of `v` satisfy

`ind D_(v ∘ φ)^N = d · ind D_v^N - (m - 1) R`

(`TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_comp`). Both indices are given by
the Riemann–Roch formula `ind D_u^N = (m - 1) χ + 2 c₁(N_u)`; the normal degree is multiplied by
`d` (`TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_comp`) and
`χ(T) = d χ(S) - R` by Riemann–Hurwitz. In particular the index is multiplied by `d` when `φ` is
unramified.

The formula agrees with the one for virtual dimensions. The unmarked virtual dimension satisfies
`D(v ∘ φ) = d · D(v) - (m - 3) R`
(`TauCeti.curveUnmarkedVirtualDimension_comp_finiteHolomorphicMap`) and the total critical order
`Z(d(v ∘ φ)) = R + d · Z(dv)`, so

`D(v ∘ φ) - 2 Z(d(v ∘ φ)) = d (D(v) - 2 Z(dv)) - (m - 1) R`

(`TauCeti.curveUnmarkedVirtualDimension_sub_comp_finiteHolomorphicMap`), and `D(u) - 2 Z(du)` is
the index of `D_u^N` for `u = v` and for `u = v ∘ φ`
(`TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_eq_unmarkedVirtualDimension_sub`).

## Main results

* `TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_comp`,
  `TauCeti.index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_comp`:
  `ind D_(v ∘ φ)^N = d · ind D_v^N - (m - 1) R`, on `W^{1,p}` and on `W^{k+1,p}`.
* `TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_comp_of_unramified`,
  `TauCeti.index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_comp_of_unramified`:
  `ind D_(v ∘ φ)^N = d · ind D_v^N` for an unramified map `φ`, on `W^{1,p}` and on `W^{k+1,p}`.
* `TauCeti.curveUnmarkedVirtualDimension_sub_comp_finiteHolomorphicMap`:
  `D(v ∘ φ) - 2 Z(d(v ∘ φ)) = d (D(v) - 2 Z(dv)) - (m - 1) R`.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §2 (the normal Cauchy–Riemann operator).
-/

public section

noncomputable section

open Bundle Module MeasureTheory
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti

open RiemannSurface SmoothAlmostComplexStructure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T]
  [T2Space T] [CompactSpace T] [ConnectedSpace T]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {v : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-! ### The virtual dimension -/

section VirtualDimension

variable (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **Critical points and the virtual dimension of a multiple cover.** For a nonconstant closed
pseudoholomorphic curve `v` and a finite holomorphic map `φ` onto its domain,
`D(v ∘ φ) - 2 Z(d(v ∘ φ)) = deg φ · (D(v) - 2 Z(dv)) - (m - 1) R(φ)`. The two differences are the
indices of the normal operators of `v ∘ φ` and of `v`, so this is the relation of
`TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_comp`. -/
theorem curveUnmarkedVirtualDimension_sub_comp_finiteHolomorphicMap
    (hJv : IsPseudoholomorphic (ofComplexManifold ℂ S) J v) (hne : ∃ x₁ x₂, v x₁ ≠ v x₂)
    (φ : FiniteHolomorphicMap T S) :
    curveUnmarkedVirtualDimension G J (v.comp (realContMDiffMap φ φ.holomorphic)) -
        2 * totalCriticalPointOrder I (v.comp (realContMDiffMap φ φ.holomorphic)) =
      RiemannSurface.degree φ *
          (curveUnmarkedVirtualDimension G J v - 2 * totalCriticalPointOrder I v) -
        (finrank ℂ G - 1) * ramificationDegree φ := by
  have hc : ⇑(v.comp (realContMDiffMap φ φ.holomorphic)) = v ∘ φ :=
    funext fun x ↦ by
      simp only [ContMDiffMap.comp_apply, coe_realContMDiffMap, Function.comp_apply]
  rw [curveUnmarkedVirtualDimension_comp_finiteHolomorphicMap, hc,
    v.contMDiff.totalCriticalPointOrder_comp_finiteHolomorphicMap hJv hne, Nat.cast_add,
    Nat.cast_mul]
  ring

end VirtualDimension

/-! ### The index of the normal operator -/

variable [T2Space N] [SigmaCompactSpace N]
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]
  (hJv : IsPseudoholomorphic (ofComplexManifold ℂ S) J v) (hne : ∃ x₁ x₂, v x₁ ≠ v x₂)
  (φ : FiniteHolomorphicMap T S)

/-- **The index of the normal operator of a multiple cover.** Let `v` be a nonconstant closed
connected pseudoholomorphic curve, critical points allowed, and `φ` a finite holomorphic map onto
its domain, of degree `d` and ramification degree `R`. For `1 < p, q < ∞`, the realizations
`W^{1,q} → L^q` of the normal operator of `v ∘ φ` and `W^{1,p} → L^p` of that of `v` satisfy
`ind D_(v ∘ φ)^N = d · ind D_v^N - (m - 1) R`, where `m - 1 = dim_ℂ G` is the complex rank of the
generalized normal bundles. -/
theorem index_sobolevL_generalizedNormalCauchyRiemannOperator_comp
    (A : letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (generalizedNormalComplexStructure hJv hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (B : haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
      haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
      letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
      letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
      FiniteBundleAtlas ℂ T G (generalizedNormalComplexStructure hJφ hφne).Fiber)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤) :
    haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
    haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
    letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJv hne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJv hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJφ hφne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJφ hφne G
    letI : AddCommGroup (zeroOneSobolevSections B volume q 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJφ hφne G).sobolevL B
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJφ hφne G)
        volume q).index =
      RiemannSurface.degree φ *
          ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJv hne G).sobolevL A
            (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJv hne G)
            volume p).index -
        finrank ℂ G * ramificationDegree φ := by
  have hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
  have hφne := exists_comp_finiteHolomorphicMap_ne hne φ
  have h := index_sobolevL_generalizedNormalCauchyRiemannOperator hJv hne G A hp hp_top
  have hφ := index_sobolevL_generalizedNormalCauchyRiemannOperator hJφ hφne G B hq hq_top
  have hc := evalFundamentalClass_firstChernClass_generalizedNormal_comp G hJv hne φ
  have hχ := φ.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
  refine hφ.trans ?_
  linear_combination 2 * hc + (finrank ℂ G : ℤ) * hχ - (RiemannSurface.degree φ : ℤ) * h

/-- **The index of the normal operator of a multiple cover, at every order.** In the setting of
`TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_comp`, for all orders `k` and `l`,
the realizations `W^{l+1,q} → W^{l,q}` of the normal operator of `v ∘ φ` and `W^{k+1,p} → W^{k,p}`
of that of `v` satisfy `ind D_(v ∘ φ)^N = d · ind D_v^N - (m - 1) R`. -/
theorem index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_comp
    (A : letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (generalizedNormalComplexStructure hJv hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ)
    (B : haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
      haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
      letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
      letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
      FiniteBundleAtlas ℂ T G (generalizedNormalComplexStructure hJφ hφne).Fiber)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤) (l : ℕ) :
    haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
    haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
    letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJv hne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJv hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p k) := Submodule.addCommGroup _
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJφ hφne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJφ hφne G
    letI : AddCommGroup (zeroOneSobolevSections B volume q l) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJφ hφne G).sobolevSuccL B
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJφ hφne G)
        volume q l).index =
      RiemannSurface.degree φ *
          ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator
            hJv hne G).sobolevSuccL A
            (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJv hne G)
            volume p k).index -
        finrank ℂ G * ramificationDegree φ := by
  have hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
  have hφne := exists_comp_finiteHolomorphicMap_ne hne φ
  have h := index_sobolevSuccL_generalizedNormalCauchyRiemannOperator hJv hne G A hp hp_top k
  have hφ := index_sobolevSuccL_generalizedNormalCauchyRiemannOperator hJφ hφne G B hq hq_top l
  have hc := evalFundamentalClass_firstChernClass_generalizedNormal_comp G hJv hne φ
  have hχ := φ.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
  refine hφ.trans ?_
  linear_combination 2 * hc + (finrank ℂ G : ℤ) * hχ - (RiemannSurface.degree φ : ℤ) * h

/-- **The normal index of an unramified cover.** For a finite holomorphic map `φ` without
ramification, the index of the normal operator of `v ∘ φ` is `deg φ` times that of `v`. -/
theorem index_sobolevL_generalizedNormalCauchyRiemannOperator_comp_of_unramified
    (hφ : ramificationDegree φ = 0)
    (A : letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (generalizedNormalComplexStructure hJv hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (B : haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
      haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
      letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
      letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
      FiniteBundleAtlas ℂ T G (generalizedNormalComplexStructure hJφ hφne).Fiber)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤) :
    haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
    haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
    letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJv hne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJv hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJφ hφne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJφ hφne G
    letI : AddCommGroup (zeroOneSobolevSections B volume q 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJφ hφne G).sobolevL B
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJφ hφne G)
        volume q).index =
      RiemannSurface.degree φ *
        ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJv hne G).sobolevL A
          (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJv hne G)
          volume p).index := by
  refine (index_sobolevL_generalizedNormalCauchyRiemannOperator_comp G hJv hne φ A hp hp_top B hq
    hq_top).trans ?_
  rw [hφ, Nat.cast_zero, mul_zero, sub_zero]

/-- **The normal index of an unramified cover, at every order.** For a finite holomorphic map `φ`
without ramification and all orders `k` and `l`, the index of the realization `W^{l+1,q} → W^{l,q}`
of the normal operator of `v ∘ φ` is `deg φ` times that of the realization `W^{k+1,p} → W^{k,p}` of
the normal operator of `v`. -/
theorem index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_comp_of_unramified
    (hφ : ramificationDegree φ = 0)
    (A : letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (generalizedNormalComplexStructure hJv hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ)
    (B : haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
      haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
      letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
      letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
      FiniteBundleAtlas ℂ T G (generalizedNormalComplexStructure hJφ hφne).Fiber)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤) (l : ℕ) :
    haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
    haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
    letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJv hne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJv hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p k) := Submodule.addCommGroup _
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJφ hφne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJφ hφne G
    letI : AddCommGroup (zeroOneSobolevSections B volume q l) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJφ hφne G).sobolevSuccL B
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJφ hφne G)
        volume q l).index =
      RiemannSurface.degree φ *
        ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator
          hJv hne G).sobolevSuccL A
          (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJv hne G)
          volume p k).index := by
  refine (index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_comp G hJv hne φ A hp hp_top k B
    hq hq_top l).trans ?_
  rw [hφ, Nat.cast_zero, mul_zero, sub_zero]

end TauCeti
