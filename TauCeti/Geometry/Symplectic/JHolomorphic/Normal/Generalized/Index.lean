/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Index
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.RiemannRoch
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.FirstChernClass

/-!
# The index of the normal Cauchy–Riemann operator of a closed curve with critical points

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a closed connected Riemann
surface into a manifold of real dimension `2m` with a smooth almost complex structure `J`. No
immersion hypothesis is made: `Z(du)` denotes the total order of the critical points of `u`
(`TauCeti.totalCriticalPointOrder`). The normal Cauchy–Riemann operator `D_u^N`
(`TauCeti.generalizedNormalCauchyRiemannOperator`) acts on the generalized normal bundle `N_u`, of
complex rank `m - 1`, so by the Riemann–Roch formula

`ind D_u^N = (m - 1) χ(S) + 2 c₁(N_u)[S]`

(`TauCeti.index_sobolevSuccL_generalizedNormalCauchyRiemannOperator`). Since
`⟨c₁(TN, J), u_*[S]⟩ = χ(S) + Z(du) + c₁(N_u)[S]`, this is

`ind D_u^N = D(u) - 2 Z(du)`, `D(u) = (m - 3)(2 - 2g) + 2 ⟨c₁(TN, J), u_*[S]⟩`

(`TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_eq_unmarkedVirtualDimension_sub`):
the index of the normal operator is the unmarked virtual dimension, less `2` for each critical
point, counted with order. For an immersed curve it is the virtual dimension. In particular a curve
whose normal operator is onto has `2 Z(du) ≤ D(u)`.

The difference from the linearized operator is `ind D_u - ind D_u^N = 3 χ(S) + 2 Z(du)`
(`TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_eq_generalizedNormal_add`). This number is
`χ(S) + 2 c₁(T_u)[S]`, the Riemann–Roch index of a real Cauchy–Riemann operator on the generalized
tangent bundle `T_u`; the operator induced by `D_u` on `T_u` is not used here. For a curve in a
surface, `m = 1`, the bundle `N_u` is zero, so `ind D_u = 3 χ(S) + 2 Z(du)` and `D(u) = 2 Z(du)`.

## Main results

* `TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator`,
  `TauCeti.index_sobolevSuccL_generalizedNormalCauchyRiemannOperator`:
  `ind D_u^N = (m - 1) χ(S) + 2 c₁(N_u)[S]`, on `W^{1,p}` and on `W^{k+1,p}`.
* `TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_eq_unmarkedVirtualDimension_sub`:
  `ind D_u^N = D(u) - 2 Z(du)`.
* `TauCeti.index_sobolevL_generalizedNormalCauchyRiemannOperator_of_injective_mfderiv`:
  `ind D_u^N = D(u)` for an immersed curve.
* `TauCeti.two_mul_totalCriticalPointOrder_le_unmarkedVirtualDimension_of_surjective`:
  `2 Z(du) ≤ D(u)` when `D_u^N` is onto.
* `TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_eq_generalizedNormal_add`:
  `ind D_u = ind D_u^N + 3 χ(S) + 2 Z(du)`.
* `TauCeti.unmarkedVirtualDimension_eq_two_mul_totalCriticalPointOrder_of_finrank_eq_two`:
  `D(u) = 2 Z(du)` for a curve in a surface.
* `TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_of_finrank_eq_two`:
  `ind D_u = 3 χ(S) + 2 Z(du)` for a curve in a surface.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), §3.3 (the generalized normal bundle and its operator).
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §2 (the normal Cauchy–Riemann operator).
-/

public section

noncomputable section

open Bundle Module MeasureTheory Set
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti

open RiemannSurface SmoothAlmostComplexStructure

variable {S E H N : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- The complex structure `J_N` of the generalized normal bundle. -/
local notation "KN" => generalizedNormalComplexStructure hJu hne

/-! ### The Riemann–Roch formula on the generalized normal bundle -/

section RiemannRoch

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]

/-- **The index of the normal operator.** For a nonconstant smooth pseudoholomorphic curve `u` on a
closed connected Riemann surface `S`, critical points allowed, the realization `W^{1,p} → Lᵖ`,
`1 < p < ∞`, of the normal operator `D_u^N` has index `(m - 1) χ(S) + 2 c₁(N_u)[S]`, where
`m - 1 = dim_ℂ G` is the complex rank of the generalized normal bundle `N_u`. -/
theorem index_sobolevL_generalizedNormalCauchyRiemannOperator
    (A : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (KN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G).sobolevL A
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G)
        volume p).index =
      finrank ℂ G * eulerChar S +
        2 * ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass G (KN).Fiber)).down := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  exact IsRealCauchyRiemannOperator.index_sobolevL_eq_finrank_mul_eulerChar_add_two_mul A _ _ hp
    hp_top

/-- **The index of the normal operator at every order.** For `1 < p < ∞` and every `k`, the
realization `W^{k+1,p} → W^{k,p}` of the normal operator `D_u^N` has index
`(m - 1) χ(S) + 2 c₁(N_u)[S]`. -/
theorem index_sobolevSuccL_generalizedNormalCauchyRiemannOperator
    (A : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (KN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p k) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G).sobolevSuccL A
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G)
        volume p k).index =
      finrank ℂ G * eulerChar S +
        2 * ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass G (KN).Fiber)).down := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  exact (IsRealCauchyRiemannOperator.index_sobolevSuccL A _ _ hp hp_top k).trans
    (index_sobolevL_generalizedNormalCauchyRiemannOperator hJu hne G A hp hp_top)

end RiemannRoch

/-! ### The virtual dimension -/

variable [T2Space N] [SigmaCompactSpace N]
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

include hJu hne in
omit [T2Space S] [CompactSpace S] [T2Space N] [SigmaCompactSpace N] [FiniteDimensional ℂ G]
  [FiniteDimensional ℂ G'] in
/-- The generalized normal bundle has complex rank `m - 1`: its model fibre `G` has one complex
dimension less than the model fibre `G'` of `(TN, J)`. -/
private theorem finrank_add_one_eq : finrank ℂ G + 1 = finrank ℂ G' := by
  have h := card_add_card_generalizedNormal hJu hne
  have hG : finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G := Fact.out
  have hG' : finrank ℝ E = 2 * finrank ℂ G' := Fact.out
  simp only [Fintype.card_fin] at h
  rw [finrank_fin_fun] at hG
  omega

/-- **The index of the normal operator and the virtual dimension.** For a nonconstant closed
connected pseudoholomorphic curve `u`, critical points allowed, `ind D_u^N = D(u) - 2 Z(du)`, where
`D(u) = (m - 3)(2 - 2g) + 2 ⟨c₁(TN, J), u_*[S]⟩` is the unmarked virtual dimension and `Z(du)` is
the total order of the critical points. -/
theorem index_sobolevL_generalizedNormalCauchyRiemannOperator_eq_unmarkedVirtualDimension_sub
    (A : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (KN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G).sobolevL A
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G)
        volume p).index =
      unmarkedVirtualDimension (finrank ℂ G') (genus S)
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down -
        2 * totalCriticalPointOrder I u := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have hrank : (finrank ℂ G : ℤ) + 1 = finrank ℂ G' :=
    mod_cast finrank_add_one_eq hJu hne G G'
  refine (index_sobolevL_generalizedNormalCauchyRiemannOperator hJu hne G A hp hp_top).trans ?_
  rw [unmarkedVirtualDimension_def,
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJu hne G G', ← hrank, eulerChar_eq_two_sub_two_mul_genus S]
  ring

/-- **The index of the normal operator of an immersed curve** is the unmarked virtual dimension
`D(u) = (m - 3)(2 - 2g) + 2 ⟨c₁(TN, J), u_*[S]⟩`. -/
theorem index_sobolevL_generalizedNormalCauchyRiemannOperator_of_injective_mfderiv
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (A : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (KN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G).sobolevL A
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G)
        volume p).index =
      unmarkedVirtualDimension (finrank ℂ G') (genus S)
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  refine (index_sobolevL_generalizedNormalCauchyRiemannOperator_eq_unmarkedVirtualDimension_sub
    hJu hne G G' A hp hp_top).trans ?_
  rw [(totalCriticalPointOrder_eq_zero_iff u.contMDiff hJu hne).2 himm, Nat.cast_zero, mul_zero,
    sub_zero]

/-- **Regular curves have few critical points.** If the normal operator `D_u^N` of a nonconstant
closed connected pseudoholomorphic curve is onto, then `2 Z(du) ≤ D(u)`: its index
`D(u) - 2 Z(du)` is the dimension of its kernel. -/
theorem two_mul_totalCriticalPointOrder_le_unmarkedVirtualDimension_of_surjective
    (A : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (KN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hsurj : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      letI := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
      haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
      Function.Surjective
        ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G).sobolevL A
            (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G)
          volume p)) :
    2 * totalCriticalPointOrder I u ≤
      unmarkedVirtualDimension (finrank ℂ G') (genus S)
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  have h := index_sobolevL_generalizedNormalCauchyRiemannOperator_eq_unmarkedVirtualDimension_sub
    hJu hne G G' A hp hp_top
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at h
  omega

/-! ### Comparison with the linearized operator -/

/-- **The linearized and the normal index.** For a nonconstant closed connected pseudoholomorphic
curve `u`, critical points allowed, `ind D_u = ind D_u^N + 3 χ(S) + 2 Z(du)`. -/
theorem index_sobolevL_linearizedCauchyRiemannOperator_eq_generalizedNormal_add
    (A : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (KN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (A' : FiniteBundleAtlas ℂ S G' (J.pullbackComplexStructure u).Fiber)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    letI := VectorBundle.restrictScalars ℝ ℂ G' (J.pullbackComplexStructure u).Fiber
    letI : AddCommGroup (zeroOneSobolevSections A' volume q 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G' hJu).sobolevL A'
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G' hJu)
        volume q).index =
      ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G).sobolevL A
          (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G)
          volume p).index +
        3 * eulerChar S + 2 * totalCriticalPointOrder I u := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (KN).Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  rw [index_sobolevL_linearizedCauchyRiemannOperator_eq_unmarkedVirtualDimension_add G' hJu A' hq
    hq_top]
  have h := index_sobolevL_generalizedNormalCauchyRiemannOperator_eq_unmarkedVirtualDimension_sub
    hJu hne G G' A hp hp_top
  linear_combination -h

/-! ### Curves in surfaces -/

include hJu hne in
/-- **Curves in a surface.** For a nonconstant closed connected pseudoholomorphic curve `u` in an
almost complex manifold of real dimension two, the generalized normal bundle is zero and the
unmarked virtual dimension is `D(u) = 2 Z(du)`. -/
theorem unmarkedVirtualDimension_eq_two_mul_totalCriticalPointOrder_of_finrank_eq_two
    (hE : finrank ℝ E = 2) :
    unmarkedVirtualDimension 1 (genus S)
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down =
      2 * totalCriticalPointOrder I u := by
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ (Fin 0 → ℂ)) :=
    ⟨by simp [hE]⟩
  rw [unmarkedVirtualDimension_def,
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJu hne (Fin 0 → ℂ) G', firstChernClass_eq_zero_of_finrank_eq_zero (by simp), map_zero,
    ULift.zero_down, eulerChar_eq_two_sub_two_mul_genus S]
  ring

include hne in
/-- **The linearized index of a curve in a surface.** For a nonconstant closed connected
pseudoholomorphic curve `u` in an almost complex manifold of real dimension two,
`ind D_u = 3 χ(S) + 2 Z(du)`. For an unramified curve, such as the identity, this is `3 χ(S)`, the
index of `∂bar` on the tangent bundle: `6` on the sphere. -/
theorem index_sobolevL_linearizedCauchyRiemannOperator_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (A : FiniteBundleAtlas ℂ S G' (J.pullbackComplexStructure u).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := VectorBundle.restrictScalars ℝ ℂ G' (J.pullbackComplexStructure u).Fiber
    -- `Submodule.addCommGroup`, given directly: instance search for it, needed by
    -- `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G' hJu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G' hJu)
        volume p).index = 3 * eulerChar S + 2 * totalCriticalPointOrder I u := by
  have hG' : finrank ℂ G' = 1 := by
    have : finrank ℝ E = 2 * finrank ℂ G' := Fact.out
    omega
  rw [index_sobolevL_linearizedCauchyRiemannOperator_eq_unmarkedVirtualDimension_add G' hJu A hp
    hp_top, hG', Nat.cast_one,
    unmarkedVirtualDimension_eq_two_mul_totalCriticalPointOrder_of_finrank_eq_two hJu hne G' hE,
    add_comm]

end TauCeti
