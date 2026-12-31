/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.VirtualDimension
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.RiemannRoch
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.ComplexStructure

/-!
# The index of the linearized operator of a closed pseudoholomorphic curve

Let `u : S → N` be a smooth pseudoholomorphic curve from a closed connected Riemann surface into a
manifold of real dimension `2m` with a smooth almost complex structure `J`. Its linearized operator
`D_u` (`TauCeti.linearizedCauchyRiemannOperator`) is a smooth real Cauchy–Riemann operator on the
complex bundle `u^*(TN, J)`, so the Riemann–Roch formula gives the index of its Sobolev
realizations `W^{k+1,p} → W^{k,p}`, `1 < p < ∞`. Since `c₁(u^*(TN, J)) = u^* c₁(TN, J)`, this is the
**closed index formula**

`ind D_u = m χ(S) + 2 ⟨c₁(TN, J), u_*[S]⟩`

(`TauCeti.index_sobolevSuccL_linearizedCauchyRiemannOperator`). The index depends only on `m`,
`χ(S)` and the Chern number, and not on `k` and `p`; it is even
(`TauCeti.IsRealCauchyRiemannOperator.even_index_sobolevL`).

This is the index of the map operator alone, for a fixed complex structure on the domain. The
deformations of the domain, modulo its infinitesimal automorphisms, contribute `6 g - 6`, and each
marked point contributes `2`. With these, the index becomes the virtual dimension
`2 ((m - 3)(1 - g) + ⟨c₁(TN, J), u_*[S]⟩ + n)` of the moduli space
(`TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_add_eq_virtualDimension`); without marked
points, `ind D_u = D(u) + 3 χ(S)` for the unmarked virtual dimension `D(u)`
(`TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_eq_unmarkedVirtualDimension_add`).

For a constant curve the Chern number vanishes and the index is `m χ(S) = 2m - 2mg`
(`TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_of_forall_eq`).

## Main results

* `TauCeti.evalFundamentalClass_firstChernClass_pullbackComplexStructure`:
  `⟨c₁(u^*(TN, J)), [S]⟩ = ⟨c₁(TN, J), u_*[S]⟩`.
* `TauCeti.index_sobolevSuccL_linearizedCauchyRiemannOperator`,
  `TauCeti.index_sobolevL_linearizedCauchyRiemannOperator`: the closed index formula, on
  `W^{k+1,p}` and on `W^{1,p}`.
* `TauCeti.finrank_ker_sobolevL_linearizedCauchyRiemannOperator_of_surjective`: when `D_u` is onto,
  the dimension of its kernel.
* `TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_eq_unmarkedVirtualDimension_add`,
  `TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_add_eq_virtualDimension`: the index and
  the virtual dimension.
* `TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_of_forall_eq`: the index at a constant
  curve.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Proposition 3.1.1 (the linearized operator) and Theorem C.1.10
  (the Riemann–Roch formula).
-/

public section

noncomputable section

open Bundle Module MeasureTheory Set
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti

open RiemannSurface SmoothAlmostComplexStructure

variable {S E H N : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

section ChernNumber

variable [IsManifold 𝓘(ℂ) ∞ S]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **The Chern number of the pulled-back tangent bundle.** For a continuous map `u : S → N` from
a closed Riemann surface into an almost complex manifold, the first Chern number of `u^*(TN, J)` is
the value of `c₁(TN, J)` on `u_*[S]`, for any complex model fibres of the two bundles. -/
theorem evalFundamentalClass_firstChernClass_pullbackComplexStructure
    {K : Type*} [FunLike K S N] [ContinuousMapClass K S N] (u : K)
    (J : SmoothAlmostComplexStructure I N) :
    (complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass G (J.pullbackComplexStructure u).Fiber) =
      (complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, map_continuous u⟩
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
  rw [pullbackComplexStructure_def,
    Bundle.ContinuousComplexStructure.firstChernClass_pullback_fiber G G',
    HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap]

end ChernNumber

section Index

variable [IsManifold 𝓘(ℂ) ∞ S] [ConnectedSpace S] [I.Boundaryless]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} {J : SmoothAlmostComplexStructure I N}
  (hu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealLinearizedIndex :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

variable (A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The closed index formula.** Let `u : S → N` be a smooth pseudoholomorphic curve from a closed
connected Riemann surface into an almost complex manifold of complex dimension `m = dim_ℂ G`. For
`1 < p < ∞`, the realization `W^{1,p} → Lᵖ` of its linearized operator `D_u` has index
`m χ(S) + 2 ⟨c₁(TN, J), u_*[S]⟩`. -/
theorem index_sobolevL_linearizedCauchyRiemannOperator (hp : 1 < p) (hp_top : p ≠ ⊤) :
    -- `Submodule.addCommGroup`, given directly: instance search for it, needed by
    -- `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
        volume p).index =
      finrank ℂ G * eulerChar S +
        2 * ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down := by
  rw [IsRealCauchyRiemannOperator.index_sobolevL_eq_finrank_mul_eulerChar_add_two_mul A _ _ hp
    hp_top, evalFundamentalClass_firstChernClass_pullbackComplexStructure G G]

/-- **The dimension of the space of solutions at a regular curve.** If the linearized operator `D_u`
of a closed connected pseudoholomorphic curve is onto on smooth sections, then for `1 < p < ∞` the
kernel of its realization `W^{1,p} → Lᵖ` has dimension `m χ(S) + 2 ⟨c₁(TN, J), u_*[S]⟩`. -/
theorem finrank_ker_sobolevL_linearizedCauchyRiemannOperator_of_surjective (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hsurj : Function.Surjective (linearizedCauchyRiemannSmoothL G hu)) :
    (finrank ℝ ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
        volume p).ker : ℤ) =
      finrank ℂ G * eulerChar S +
        2 * ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down := by
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  rw [linearizedCauchyRiemannSmoothL_def,
    IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A _ _ hp hp_top] at hsurj
  rw [← index_sobolevL_linearizedCauchyRiemannOperator G hu A hp hp_top]
  exact (ContinuousLinearMap.index_of_surjective _ hsurj).symm

/-- **The closed index formula at every order.** For `1 < p < ∞` and every `k`, the realization
`W^{k+1,p} → W^{k,p}` of the linearized operator `D_u` of a closed connected pseudoholomorphic curve
has index `m χ(S) + 2 ⟨c₁(TN, J), u_*[S]⟩`. -/
theorem index_sobolevSuccL_linearizedCauchyRiemannOperator (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) :
    -- `Submodule.addCommGroup`, given directly: instance search for it, needed by
    -- `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p k) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevSuccL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
        volume p k).index =
      finrank ℂ G * eulerChar S +
        2 * ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down := by
  rw [IsRealCauchyRiemannOperator.index_sobolevSuccL A _ _ hp hp_top,
    index_sobolevL_linearizedCauchyRiemannOperator G hu A hp hp_top]

/-- **The index and the unmarked virtual dimension.** The index of the linearized operator of a
closed connected pseudoholomorphic curve is its unmarked virtual dimension
`(m - 3)(2 - 2g) + 2 ⟨c₁(TN, J), u_*[S]⟩` plus `3 χ(S) = 6 - 6 g`, the index of `∂bar` on the
tangent bundle of the domain. -/
theorem index_sobolevL_linearizedCauchyRiemannOperator_eq_unmarkedVirtualDimension_add
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    -- `Submodule.addCommGroup`, given directly: instance search for it, needed by
    -- `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
        volume p).index =
      unmarkedVirtualDimension (finrank ℂ G) (genus S)
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down +
        3 * eulerChar S := by
  rw [index_sobolevL_linearizedCauchyRiemannOperator G hu A hp hp_top,
    unmarkedVirtualDimension_def, eulerChar_eq_two_sub_two_mul_genus S]
  ring

/-- **The index and the virtual dimension with marked points.** Adding to the index of the
linearized operator the signed dimension `6 g - 6 + 2 n` of the deformations of the domain with `n`
marked points gives the virtual dimension of the moduli space. -/
theorem index_sobolevL_linearizedCauchyRiemannOperator_add_eq_virtualDimension
    (hp : 1 < p) (hp_top : p ≠ ⊤) (n : ℕ) :
    -- `Submodule.addCommGroup`, given directly: instance search for it, needed by
    -- `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
        volume p).index + (6 * genus S - 6 + 2 * n) =
      virtualDimension (finrank ℂ G) (genus S) n
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
          (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down := by
  rw [index_sobolevL_linearizedCauchyRiemannOperator G hu A hp hp_top,
    virtualDimension_eq_index_add, eulerChar_eq_two_sub_two_mul_genus S]

/-- **The index at a constant curve.** The linearized operator of a constant curve on a closed
connected Riemann surface has index `m χ(S) = 2m - 2mg`, since the Chern number vanishes. -/
theorem index_sobolevL_linearizedCauchyRiemannOperator_of_forall_eq {y : N} (hy : ∀ x, u x = y)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    -- `Submodule.addCommGroup`, given directly: instance search for it, needed by
    -- `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
        volume p).index = finrank ℂ G * eulerChar S := by
  have hconst : (⟨u, u.contMDiff.continuous⟩ : C(S, N)) = ContinuousMap.const S y :=
    ContinuousMap.ext hy
  rw [index_sobolevL_linearizedCauchyRiemannOperator G hu A hp hp_top, hconst,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.mapFundamentalClass_const _ _ two_ne_zero, map_zero, ULift.zero_down,
    mul_zero, add_zero]

end Index

end TauCeti
