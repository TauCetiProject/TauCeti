/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient.Flow
public import TauCeti.Geometry.Symplectic.Annulus.Block
public import TauCeti.Geometry.Symplectic.Annulus.Block.ExitTime
import TauCeti.Topology.Maps.OpenQuotient

/-!
# The cut-off gradient flow on the compact block of the diagonal quotient

Let `S_k`, `k ∈ ℤ/N`, be generating functions of a chain of twist maps of the strip `ℝ × [0, 1]`,
in the convention `y = -∂₁ S_k(x, X)`, `Y = ∂₂ S_k(x, X)`, invariant under the diagonal
translation `(x, X) ↦ (x + 1, X + 1)`, and let `W(q) = Σ_k S_k(q_k, q_(k+1))` be their cyclic
action, descended to the diagonal quotient `Q = (ℤ/N → ℝ) ⧸ ℤ 1` of the configuration space
(`TauCeti.quotientCyclicAction`). In the generating-function proof of the Poincaré–Birkhoff
theorem, the rest points of a complete flow on `Q` which is the negative gradient flow of `W` near
the compact block `K` of configurations with momenta in `[0, 1]`
(`TauCeti.exists_isCompleteVectorField_eventuallyEq_neg_mgradient_quotientCyclicAction`) are
counted inside `K` by the cup-length count of Conley and Zehnder
(`Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`). That count asks the
flow for three properties on the block: its exit time from `K` is continuous on `K`, its exit set
is the set of points of exit time zero, and a Lyapunov function strictly decreases along its
nonconstant orbits. This file proves them for the global flow `φ` of such a vector field `V`.

The exit time was computed on the configuration space `ℤ/N → ℝ`
(`TauCeti.exitTime_eq_zero_iff_exists_stripGeneratingSource_snd_mem`,
`TauCeti.continuousOn_exitTime_of_hasDerivAt_stripGeneratingSource`), where the block is not
compact. The vector field `V` lifts to the field `q ↦ V [q]` on configurations, whose global flow
`ψ` lies over `φ`, `[ψ_t q] = φ_t [q]` (`AddSubgroup.quotientMk_globalFlow_mpullback`), and moves
the positions with velocities `y_k - Y_(k-1)` wherever `V` is the negative gradient
(`TauCeti.mgradient_quotientCyclicAction`). The exit time of `ψ` from the preimage of `K` at `q` is
the exit time of `φ` from `K` at `[q]` (`Flow.exitTime_preimage`), so:

* a point `[q]` of `K` has exit time zero exactly when the momentum of some negative factor is on a
  face `y_k ∈ {0, 1}` (`TauCeti.exitTime_globalFlow_coe_eq_zero_iff`);
* for closed `K` the exit time is continuous on `K`
  (`TauCeti.continuousOn_exitTime_globalFlow`), since the projection is an open quotient map.

Finally, when `V` is a nonnegative multiple of `-grad W` everywhere and vanishes off the block of
the generating domains, as the cut-off field does, `W` strictly decreases along every nonconstant
orbit of `φ` (`TauCeti.quotientCyclicAction_globalFlow_lt`).

## Main results

* `TauCeti.exitTime_globalFlow_coe_eq_zero_iff`: the exit set of the block of the diagonal
  quotient.
* `TauCeti.continuousOn_exitTime_globalFlow`: continuity of the exit time on the block.
* `TauCeti.quotientCyclicAction_globalFlow_lt`: the cyclic action strictly decreases along the
  nonconstant orbits of the flow.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open Bundle Set Topology TauCeti.Manifold VectorField
open scoped Manifold ContDiff

namespace TauCeti

variable {N : ℕ} [NeZero N] {S : ZMod N → ℝ × ℝ → ℝ} (hS : ∀ i, Function.Periodic (S i) (1, 1))
  {V : (y : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) →
    TangentSpace 𝓘(ℝ, ZMod N → ℝ) y}
  (hV : ContMDiff 𝓘(ℝ, ZMod N → ℝ) 𝓘(ℝ, ZMod N → ℝ).tangent 1
    (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ZMod N → ℝ) _)))
  (hVc : IsCompleteVectorField V)

/-! ### The exit time from the block -/

section ExitTime

variable {U : Set (ZMod N → ℝ)}
  {K : Set ((ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ))} {P : Set (ZMod N)}

variable (hU : IsOpen U) (hKU : QuotientAddGroup.mk ⁻¹' K ⊆ U)
  (hK : ∀ q ∈ U, (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K ↔
    ∀ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ Icc (0 : ℝ) 1)
  (hS2 : ∀ q ∈ U, ∀ k, ContDiffAt ℝ 2 (S k) (q k, q (k + 1)))
  (hVU : letI := diagonalQuotientRiemannianBundle (ZMod N)
    ∀ q ∈ U, V q = -mgradient 𝓘(ℝ, ZMod N → ℝ) (quotientCyclicAction hS)
      (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)))
  (htgt : ∀ q : ZMod N → ℝ, (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K →
    ∀ k, (stripGeneratingTarget (S k) (q k, q (k + 1))).2 ∈ Icc (0 : ℝ) 1)
  (hiff : ∀ q : ZMod N → ℝ, (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K →
    ∀ k, ∀ c ∈ ({0, 1} : Set ℝ), (stripGeneratingTarget (S k) (q k, q (k + 1))).2 = c ↔
      (stripGeneratingSource (S k) (q k, q (k + 1))).2 = c)
  (hface : ∀ q : ZMod N → ℝ, (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K →
    ∀ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ) →
      ∃ B, 0 < B ∧ ∀ v, B * fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) v (0, 1) =
        -fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) v (1, 0))
  (hpos : ∀ q : ZMod N → ℝ, (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K →
    ∀ k ∈ P, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ) →
      fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) (0, 1) (1, 0) < 0)
  (hneg : ∀ q : ZMod N → ℝ, (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K →
    ∀ k ∉ P, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ) →
      0 < fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) (0, 1) (1, 0))
  (hP : ∀ k ∈ P, k + 1 ∉ P)
  (hfull : ∀ q : ZMod N → ℝ, (q : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K →
    ∀ c ∈ ({0, 1} : Set ℝ), ∃ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ≠ c)

include hS2 hVU in
/-- Where the field is the negative gradient, the lifted flow moves the positions with velocities
`y_k - Y_(k-1)`. -/
private theorem hasDerivAt_globalFlow_mpullback_zero {q : ZMod N → ℝ} (hq : q ∈ U) :
    HasDerivAt (fun t ↦ globalFlow _
        ((AddSubgroup.zmultiples (1 : ZMod N → ℝ)).contMDiff_mpullback_quotientMk hV)
        ((AddSubgroup.zmultiples (1 : ZMod N → ℝ)).isCompleteVectorField_mpullback_quotientMk hVc)
        t q)
      (fun i ↦ (stripGeneratingSource (S i) (q i, q (i + 1))).2 -
        (stripGeneratingTarget (S (i - 1)) (q (i - 1), q i)).2) 0 := by
  let := diagonalQuotientRiemannianBundle (ZMod N)
  have h := (AddSubgroup.zmultiples (1 : ZMod N → ℝ)).hasDerivAt_globalFlow_mpullback hV hVc 0 q
  rw [Flow.map_zero_apply, hVU q hq, mgradient_quotientCyclicAction hS fun i ↦
    ((hS2 q hq i).differentiableAt (by norm_num))] at h
  have hv : (fun i ↦ (stripGeneratingSource (S i) (q i, q (i + 1))).2 -
      (stripGeneratingTarget (S (i - 1)) (q (i - 1), q i)).2) =
      -fun i ↦ (stripGeneratingTarget (S (i - 1)) (q (i - 1), q i)).2 -
        (stripGeneratingSource (S i) (q i, q (i + 1))).2 := by
    funext i
    simp only [Pi.neg_apply, neg_sub]
  rwa [hv]

include hU hKU hK hS2 hVU htgt hiff hface hpos hneg hP hfull in
/-- **The exit set of the block of the diagonal quotient.** Let `φ` be the global flow of a
complete `C¹` vector field `V` on the diagonal quotient which is the negative gradient of the
cyclic action on the classes of an open set `U` of configurations containing the preimage of the
block `K`, and let the face hypotheses of
`TauCeti.exitTime_eq_zero_iff_exists_stripGeneratingSource_snd_mem` hold at every configuration
over `K`. A point `[x]` of `K` has exit time zero from `K` exactly when the momentum of some
negative factor is on a face. -/
theorem exitTime_globalFlow_coe_eq_zero_iff {x : ZMod N → ℝ}
    (hx : (x : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)) ∈ K) :
    (globalFlow V hV hVc).exitTime K x = 0 ↔
      ∃ k ∉ P, (stripGeneratingSource (S k) (x k, x (k + 1))).2 ∈ ({0, 1} : Set ℝ) := by
  rw [← Flow.exitTime_preimage
    ((AddSubgroup.zmultiples (1 : ZMod N → ℝ)).quotientMk_globalFlow_mpullback hV hVc)]
  exact exitTime_eq_zero_iff_exists_stripGeneratingSource_snd_mem hU hKU hK hS2
    (fun q hq ↦ hasDerivAt_globalFlow_mpullback_zero hS hV hVc hS2 hVU hq) htgt hiff hface
    hpos hneg hP hfull hx

include hU hKU hK hS2 hVU htgt hiff hface hpos hneg hP hfull in
/-- **Continuity of the exit time from the block of the diagonal quotient.** In the setting of
`TauCeti.exitTime_globalFlow_coe_eq_zero_iff`, if the block `K` is closed, the exit time of the
global flow from `K` is continuous on `K` as a map to `[0, ∞]`. -/
theorem continuousOn_exitTime_globalFlow (hKc : IsClosed K) :
    ContinuousOn ((globalFlow V hV hVc).exitTime K) K := by
  have h := continuousOn_exitTime_of_hasDerivAt_stripGeneratingSource hU hKU hK hS2
    (fun q hq ↦ hasDerivAt_globalFlow_mpullback_zero hS hV hVc hS2 hVU hq) htgt hiff hface
    hpos hneg hP hfull (hKc.preimage continuous_quotient_mk')
  rw [funext (Flow.exitTime_preimage
    ((AddSubgroup.zmultiples (1 : ZMod N → ℝ)).quotientMk_globalFlow_mpullback hV hVc))] at h
  exact (QuotientAddGroup.isOpenQuotientMap_mk).continuousOn_comp_iff.1 h

end ExitTime

/-! ### The cyclic action as a Lyapunov function -/

/-- **The cyclic action strictly decreases along nonconstant orbits.** Let every generating
function `S_i` be `C¹` on an open set `U_i`, and let `V` be a complete `C¹` vector field on the
diagonal quotient which is a nonnegative multiple of the negative gradient of the descended cyclic
action `W` at every point and vanishes off the block of the `U_i`, such as the field of
`TauCeti.exists_isCompleteVectorField_eventuallyEq_neg_mgradient_quotientCyclicAction`. If the
global flow of `V` moves `y` by a positive time `t`, then `W` is strictly smaller at the moved
point. -/
theorem quotientCyclicAction_globalFlow_lt {U : ZMod N → Set (ℝ × ℝ)} (hU : ∀ i, IsOpen (U i))
    (hSU : ∀ i, ContDiffOn ℝ 1 (S i) (U i))
    (hVg : letI := diagonalQuotientRiemannianBundle (ZMod N)
      ∀ y, ∃ c : ℝ, 0 ≤ c ∧ V y = c • -mgradient 𝓘(ℝ, ZMod N → ℝ) (quotientCyclicAction hS) y)
    (hV0 : ∀ y ∉ quotientCyclicBlock U, V y = 0)
    {y : (ZMod N → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod N → ℝ)} {t : ℝ} (ht : 0 < t)
    (hty : globalFlow V hV hVc t y ≠ y) :
    quotientCyclicAction hS (globalFlow V hV hVc t y) < quotientCyclicAction hS y := by
  -- the field does not vanish at `y`, since otherwise `y` would be a rest point
  have hy : V (globalFlow V hV hVc 0 y) ≠ 0 := by
    rw [Flow.map_zero_apply]
    exact fun h ↦ hty ((forall_globalFlow_eq_self_iff hV hVc y).2 h t)
  have h := quotientCyclicAction_lt_of_ne_zero hS hU hSU (fun z _ ↦ hV z) hVg hV0
    (isMIntegralCurve_globalFlow hV hVc y) hy ht
  rwa [Flow.map_zero_apply] at h

end TauCeti
