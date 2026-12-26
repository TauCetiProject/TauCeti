/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Approximation
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Localization
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Maurer–Cartan forms and the adjoint action on the critical gauge class

Let `G` be a closed subgroup of `U(n)` with Lie algebra `𝔤`, let `d` be the dimension of `E` and
`1 ≤ k < d`. For gauge transformations `O` of the critical class `G^{k,d/k}`
(`ClosedSubgroup.MemWkp`, `ClosedSubgroup.MemWkpLoc`) this file shows:

* the right and left Maurer–Cartan forms `O;v = (∂ᵥO) O⁻¹` and `O⁻¹ ∂ᵥO` are in `W^{k-1,d/k}`,
  depend continuously on `O`, and take values in `𝔤` almost everywhere;
* for `j ≤ k` and `j < m < d`, the adjoint action `(O, B) ↦ Ad(O) B = O B O⁻¹` maps
  `G^{k,d/k} × W^{j,d/m}` to `W^{j,d/m}`, and it is jointly continuous. For `j = m ≥ 1` the same
  holds for bounded `B` with bounded convergence in `L^∞` (`TauCeti.BoundedTendstoLp`), which is
  weaker than convergence in `L^∞`. If `B` has values in `𝔤` almost everywhere, so does `Ad(O) B`,
  for every `O` with values in `G` almost everywhere
  (`ClosedSubgroup.ae_conj_mem_matrixLieAlgebra`);
* for `O ∈ G^{1,d}_loc` and `B ∈ W^{1,p}_loc` with `p > 1`, in dimension `d ≥ 2`, the weak
  derivatives of bilinear products `L(O, B)` are given by the Leibniz rule, and
  `∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere.

The regularity statements are proved on bounded Lipschitz domains, and for the local classes on
arbitrary open sets. They are instances of the products of `G^{k,d/k}` with Sobolev functions
(`ClosedSubgroup.MemWkp.tendstoWkp_bilin`).

## Main results

* `ClosedSubgroup.MemWkp.memWkp_bilin_inv_weakDeriv`,
  `ClosedSubgroup.MemWkp.tendstoWkp_bilin_inv_weakDeriv` and their local forms: bilinear products of
  `O⁻¹` with the derivative of `O`, of which the two Maurer–Cartan forms are instances.
* `ClosedSubgroup.MemWkp.memWkp_rightMaurerCartan`,
  `ClosedSubgroup.MemWkp.tendstoWkp_rightMaurerCartan`, the versions `leftMaurerCartan` and their
  local forms: Maurer–Cartan forms.
* `ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mem_matrixLieAlgebra_of_critical`,
  `ClosedSubgroup.MemWkpLoc.ae_leftMaurerCartan_mem_matrixLieAlgebra_of_critical`: their values.
* `ClosedSubgroup.MemWkp.memWkp_conj`, `ClosedSubgroup.MemWkp.tendstoWkp_conj` and their local
  forms: the adjoint action.
* `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_bilin`, `ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj`:
  the Leibniz rules for bilinear products of `O ∈ G^{1,d}_loc` with maps of class `W^{1,p}_loc`,
  `p > 1`, and for the adjoint action.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemma 3.4).
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Bornology ContinuousLinearMap Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace ClosedSubgroup

-- As in `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`, weak derivatives of matrix-valued maps are
-- bound without a type ascription, so that their codomain carries the topology of the norm.

variable {n 𝕜 E E' ι : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
  {j k m : ℕ} {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure] {l : Filter ι}
  {O : ι → E → Matrix n n 𝕜} {O₀ : E → Matrix n n 𝕜}

/-! ### Maurer–Cartan forms -/

section Bilin

-- The spaces of continuous linear maps carry the topologies of the norms, as in the comment above;
-- the plain `Matrix n n 𝕜 →L[ℝ] (E →L[ℝ] Matrix n n 𝕜) →L[ℝ] H` would elaborate with the product
-- topology of the matrices.
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
    (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ →L[ℝ] H) _ _ _ _)

/-- **Products of `O⁻¹` and the derivative of `O` are of class `W^{k-1,d/k}`.** On a bounded
Lipschitz domain, let `1 ≤ k < d` and let `O ∈ G^{k,d/k}(Ω)` have weak derivative `D`. Then
`L(O⁻¹, D) ∈ W^{k-1,d/k}(Ω)` for every bilinear `L`. -/
theorem MemWkp.memWkp_bilin_inv_weakDeriv (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) Ω (fun x => L (O₀ x)⁻¹ (D x)) μ :=
  h.inv.memWkp_bilin L hΩ hb (Nat.sub_le k 1) hkd.le (Nat.sub_le k 1) hk hkd
    (fun h => absurd h (by omega))
    (TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn (by simpa only [Nat.sub_add_cancel hk] using h.memWkp)
      hD)

/-- **Products of `O⁻¹` and the derivative of `O` are of class `W^{k-1,d/k}_loc`.** Let `1 ≤ k < d`
and let `O ∈ G^{k,d/k}_loc(Ω)` have weak derivative `D`. Then `L(O⁻¹, D) ∈ W^{k-1,d/k}(W)` for every
bilinear `L` and every open `W` with compact closure in `Ω`. -/
theorem MemWkpLoc.memWkp_bilin_inv_weakDeriv (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) W (fun x => L (O₀ x)⁻¹ (D x)) μ :=
  h.inv.memWkp_bilin L (Nat.sub_le k 1) hkd.le (Nat.sub_le k 1) hk hkd
    (fun h => absurd h (by omega))
    (fun _ hV hVΩ => TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using h.memWkp hV hVΩ)
      (hD.mono (subset_closure.trans hVΩ))) hW hWΩ

/-- **Products of `O⁻¹` and the derivative of `O` depend continuously on `O ∈ G^{k,d/k}`.** On a
bounded Lipschitz domain, let `1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}(Ω)`, with weak derivatives
`D i` and `D₀`, then `L((O i)⁻¹, D i) → L(O₀⁻¹, D₀)` in `W^{k-1,d/k}(Ω)` for every bilinear `L`. -/
theorem MemWkp.tendstoWkp_bilin_inv_weakDeriv (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ᶠ i in l, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i))
    (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkp (k - 1) (finrank ℝ E / k) Ω (fun i x => L (O i x)⁻¹ (D i x))
      (fun x => L (O₀ x)⁻¹ (D₀ x)) l μ :=
  tendstoWkp_bilin L hΩ hb (Nat.sub_le k 1) hkd.le (Nat.sub_le k 1) hk hkd
    (hO.mono fun _ hi => hi.inv) hO₀.inv
    (tendstoWkp_inv hO hO₀ h) (fun h => absurd h (by omega))
    (by
      filter_upwards [hO, hD] with i hi hDi using TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
        (by simpa only [Nat.sub_add_cancel hk] using hi.memWkp) hDi)
    (TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using hO₀.memWkp) hD₀)
    (TauCeti.TendstoWkp.of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using h) hD hD₀)

/-- **Products of `O⁻¹` and the derivative of `O` depend continuously on `O ∈ G^{k,d/k}_loc`.** Let
`1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)`, with weak derivatives `D i` and `D₀`, then
`L((O i)⁻¹, D i) → L(O₀⁻¹, D₀)` in `W^{k-1,d/k}_loc(Ω)` for every bilinear `L`. -/
theorem MemWkpLoc.tendstoWkpLoc_bilin_inv_weakDeriv (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ᶠ i in l, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i))
    (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkpLoc (k - 1) (finrank ℝ E / k) Ω (fun i x => L (O i x)⁻¹ (D i x))
      (fun x => L (O₀ x)⁻¹ (D₀ x)) l μ :=
  tendstoWkpLoc_bilin L (Nat.sub_le k 1) hkd.le (Nat.sub_le k 1) hk hkd
    (hO.mono fun _ hi => hi.inv) hO₀.inv
    (tendstoWkpLoc_inv hO hO₀ h) (fun h => absurd h (by omega))
    (fun _ hW hWΩ => by
      filter_upwards [hO, hD] with i hi hDi using TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
        (by simpa only [Nat.sub_add_cancel hk] using hi.memWkp hW hWΩ)
        (hDi.mono (subset_closure.trans hWΩ)))
    (fun _ hW hWΩ => TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using hO₀.memWkp hW hWΩ)
      (hD₀.mono (subset_closure.trans hWΩ)))
    (TauCeti.TendstoWkpLoc.of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using h) hD hD₀)

end Bilin

/-- **The right Maurer–Cartan form is of class `W^{k-1,d/k}`.** On a bounded Lipschitz domain, let
`1 ≤ k < d` and let `O ∈ G^{k,d/k}(Ω)` have weak derivative `D`. Then the one-form
`v ↦ O;v = (∂ᵥO) O⁻¹` is in `W^{k-1,d/k}(Ω)`. -/
theorem MemWkp.memWkp_rightMaurerCartan (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) Ω
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D x) (O₀ x)⁻¹) μ := by
  simpa only [ContinuousLinearMap.flip_apply] using
    MemWkp.memWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip
      hΩ hb hk hkd h hD

/-- **The right Maurer–Cartan form is of class `W^{k-1,d/k}_loc`.** Let `1 ≤ k < d` and let
`O ∈ G^{k,d/k}_loc(Ω)` have weak derivative `D`. Then the one-form `v ↦ O;v = (∂ᵥO) O⁻¹` is in
`W^{k-1,d/k}(W)` for every open `W` with compact closure in `Ω`. -/
theorem MemWkpLoc.memWkp_rightMaurerCartan (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) W
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D x) (O₀ x)⁻¹) μ := by
  simpa only [ContinuousLinearMap.flip_apply] using
    MemWkpLoc.memWkp_bilin_inv_weakDeriv
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip hk hkd h hD hW hWΩ

/-- **The right Maurer–Cartan form depends continuously on `O ∈ G^{k,d/k}`.** On a bounded
Lipschitz domain, let `1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}(Ω)`, then the one-forms
`v ↦ O;v = (∂ᵥO) O⁻¹` converge in `W^{k-1,d/k}(Ω)`. -/
theorem MemWkp.tendstoWkp_rightMaurerCartan (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ᶠ i in l, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i))
    (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkp (k - 1) (finrank ℝ E / k) Ω
      (fun i x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D i x) (O i x)⁻¹)
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D₀ x) (O₀ x)⁻¹) l μ := by
  simpa only [ContinuousLinearMap.flip_apply] using
    MemWkp.tendstoWkp_bilin_inv_weakDeriv
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip hΩ hb hk hkd hO hO₀ h hD hD₀

/-- **The right Maurer–Cartan form depends continuously on `O ∈ G^{k,d/k}_loc`.** Let
`1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)`, then the one-forms `v ↦ O;v = (∂ᵥO) O⁻¹`
converge in `W^{k-1,d/k}_loc(Ω)`. -/
theorem MemWkpLoc.tendstoWkpLoc_rightMaurerCartan (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ᶠ i in l, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i))
    (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkpLoc (k - 1) (finrank ℝ E / k) Ω
      (fun i x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D i x) (O i x)⁻¹)
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D₀ x) (O₀ x)⁻¹) l μ := by
  simpa only [ContinuousLinearMap.flip_apply] using
    MemWkpLoc.tendstoWkpLoc_bilin_inv_weakDeriv
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip hk hkd hO hO₀ h hD hD₀

/-- **The left Maurer–Cartan form is of class `W^{k-1,d/k}`.** On a bounded Lipschitz domain, let
`1 ≤ k < d` and let `O ∈ G^{k,d/k}(Ω)` have weak derivative `D`. Then the one-form
`v ↦ O⁻¹ ∂ᵥO` is in `W^{k-1,d/k}(Ω)`. -/
theorem MemWkp.memWkp_leftMaurerCartan (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) Ω
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O₀ x)⁻¹ (D x)) μ :=
  MemWkp.memWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E)
    hΩ hb hk hkd h hD

/-- **The left Maurer–Cartan form is of class `W^{k-1,d/k}_loc`.** Let `1 ≤ k < d` and let
`O ∈ G^{k,d/k}_loc(Ω)` have weak derivative `D`. Then the one-form `v ↦ O⁻¹ ∂ᵥO` is in
`W^{k-1,d/k}(W)` for every open `W` with compact closure in `Ω`. -/
theorem MemWkpLoc.memWkp_leftMaurerCartan (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) W
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O₀ x)⁻¹ (D x)) μ :=
  MemWkpLoc.memWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E)
    hk hkd h hD hW hWΩ

/-- **The left Maurer–Cartan form depends continuously on `O ∈ G^{k,d/k}`.** On a bounded
Lipschitz domain, let `1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}(Ω)`, then the one-forms
`v ↦ O⁻¹ ∂ᵥO` converge in `W^{k-1,d/k}(Ω)`. -/
theorem MemWkp.tendstoWkp_leftMaurerCartan (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ᶠ i in l, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i))
    (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkp (k - 1) (finrank ℝ E / k) Ω
      (fun i x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O i x)⁻¹ (D i x))
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O₀ x)⁻¹ (D₀ x)) l μ :=
  MemWkp.tendstoWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E)
    hΩ hb hk hkd hO hO₀ h hD hD₀

/-- **The left Maurer–Cartan form depends continuously on `O ∈ G^{k,d/k}_loc`.** Let
`1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)`, then the one-forms `v ↦ O⁻¹ ∂ᵥO`
converge in `W^{k-1,d/k}_loc(Ω)`. -/
theorem MemWkpLoc.tendstoWkpLoc_leftMaurerCartan (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ᶠ i in l, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i))
    (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkpLoc (k - 1) (finrank ℝ E / k) Ω
      (fun i x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O i x)⁻¹ (D i x))
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O₀ x)⁻¹ (D₀ x)) l μ :=
  MemWkpLoc.tendstoWkpLoc_bilin_inv_weakDeriv
    ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E) hk hkd hO hO₀ h hD hD₀

/-- **The right Maurer–Cartan form is `𝔤`-valued.** Let `1 ≤ k ≤ d` and let `O ∈ G^{k,d/k}_loc(Ω)`
have weak derivative `D`. For almost every `x ∈ Ω`, the matrices `O;v = (D x v) (O x)⁻¹` lie in the
Lie algebra of `G`. -/
theorem MemWkpLoc.ae_rightMaurerCartan_mem_matrixLieAlgebra_of_critical (hk : 1 ≤ k)
    (hkd : k ≤ finrank ℝ E) (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D x v * (O₀ x)⁻¹ ∈ G.matrixLieAlgebra :=
  (h.memWkpLoc_one_finrank hk hkd).ae_rightMaurerCartan_mem_matrixLieAlgebra le_rfl hD

/-- **The left Maurer–Cartan form is `𝔤`-valued.** Let `1 ≤ k ≤ d` and let `O ∈ G^{k,d/k}_loc(Ω)`
have weak derivative `D`. For almost every `x ∈ Ω`, the matrices `(O x)⁻¹ (D x v)` lie in the Lie
algebra of `G`. -/
theorem MemWkpLoc.ae_leftMaurerCartan_mem_matrixLieAlgebra_of_critical (hk : 1 ≤ k)
    (hkd : k ≤ finrank ℝ E) (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, (O₀ x)⁻¹ * D x v ∈ G.matrixLieAlgebra :=
  (h.memWkpLoc_one_finrank hk hkd).ae_leftMaurerCartan_mem_matrixLieAlgebra le_rfl hD

/-! ### The adjoint action -/

section Conj

variable {B : ι → E → Matrix n n 𝕜} {B₀ : E → Matrix n n 𝕜}

/-- **The adjoint action of `G^{k,d/k}` preserves `W^{j,d/m}`.** On a bounded Lipschitz domain, let
`j ≤ k ≤ d` and `j ≤ m` with `1 ≤ m < d`. If `O ∈ G^{k,d/k}(Ω)` and `B ∈ W^{j,d/m}(Ω; M_n(𝕜))`, with
`B` bounded in case `j = m`, then `Ad(O) B = O B O⁻¹ ∈ W^{j,d/m}(Ω; M_n(𝕜))`. -/
theorem MemWkp.memWkp_conj (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E))
    (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E) (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
    (hO : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (hB₀ : j = m → MemLp B₀ ∞ (μ.restrict Ω)) (hB : TauCeti.MemWkp j (finrank ℝ E / m) Ω B₀ μ) :
    TauCeti.MemWkp j (finrank ℝ E / m) Ω (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) μ := by
  simpa only [ContinuousLinearMap.flip_apply, mul_apply', Pi.inv_apply] using
    hO.inv.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip hΩ hb hjk hkd hjm hm hmd
      (fun h => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).memLp_of_bilin ∞ hO.memLp_top (hB₀ h))
      (hO.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hjk hkd hjm hm hmd hB₀ hB)

/-- **The adjoint action of `G^{k,d/k}_loc` preserves `W^{j,d/m}_loc`.** Let `j ≤ k ≤ d` and
`j ≤ m` with `1 ≤ m < d`. If `O ∈ G^{k,d/k}_loc(Ω)` and `B ∈ W^{j,d/m}_loc(Ω; M_n(𝕜))`, with `B`
locally bounded in case `j = m`, then `Ad(O) B = O B O⁻¹ ∈ W^{j,d/m}_loc(Ω; M_n(𝕜))`. -/
theorem MemWkpLoc.memWkp_conj (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E)
    (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
    (hO : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (hB₀ : j = m → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemLp B₀ ∞ (μ.restrict W))
    (hB : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp j (finrank ℝ E / m) W B₀ μ)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp j (finrank ℝ E / m) W (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) μ := by
  simpa only [ContinuousLinearMap.flip_apply, mul_apply', Pi.inv_apply] using
    hO.inv.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip hjk hkd hjm hm hmd
      (fun h V hV hVΩ => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).memLp_of_bilin ∞
        (hO.memWkp_of_isCompact_closure hV hVΩ).memLp_top (hB₀ h V hV hVΩ))
      (fun _ hV hVΩ =>
        hO.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hjk hkd hjm hm hmd hB₀ hB hV
          hVΩ) hW hWΩ

/-- **The adjoint action is jointly continuous.** On a bounded Lipschitz domain, let `j ≤ k ≤ d` and
`j ≤ m` with `1 ≤ m < d`. If `O i → O₀` in `G^{k,d/k}(Ω)` and `B i → B₀` in `W^{j,d/m}(Ω; M_n(𝕜))`,
and in case `j = m` also `B i → B₀` boundedly in `L^∞(Ω)`, then `Ad(O i) B i → Ad(O₀) B₀` in
`W^{j,d/m}(Ω)`. -/
theorem MemWkp.tendstoWkp_conj (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E)
    (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (hOt : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ)
    (hBb : j = m → TauCeti.BoundedTendstoLp ∞ B B₀ l (μ.restrict Ω))
    (hB : ∀ᶠ i in l, TauCeti.MemWkp j (finrank ℝ E / m) Ω (B i) μ)
    (hB₀ : TauCeti.MemWkp j (finrank ℝ E / m) Ω B₀ μ)
    (hBt : TauCeti.TendstoWkp j (finrank ℝ E / m) Ω B B₀ l μ) :
    TauCeti.TendstoWkp j (finrank ℝ E / m) Ω (fun i x => O i x * B i x * (O i x)⁻¹)
      (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) l μ := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  simpa only [ContinuousLinearMap.flip_apply, mul_apply', Pi.inv_apply] using
    tendstoWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip hΩ hb hjk hkd hjm hm hmd
      (hO.mono fun _ hi => hi.inv) hO₀.inv (tendstoWkp_inv hO hO₀ hOt)
      (fun h => (boundedTendstoLp_top hO hO₀
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd)
          hb.measure_lt_top.ne hOt).bilin
            (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) (hBb h))
      (by filter_upwards [hO, hB, eventually_imp_distrib_left.2 fun h => (hBb h).memLp]
        with i hi hBi hBi' using
          hi.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hjk hkd hjm hm hmd hBi'
            hBi)
      (hO₀.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hjk hkd hjm hm hmd
        (fun h => (hBb h).memLp_lim) hB₀)
      (tendstoWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hjk hkd hjm hm hmd hO
        hO₀ hOt hBb hB hB₀ hBt)

/-- **The adjoint action is jointly continuous, locally.** Let `j ≤ k ≤ d` and `j ≤ m` with
`1 ≤ m < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)` and `B i → B₀` in `W^{j,d/m}_loc(Ω; M_n(𝕜))`, and
in case `j = m` also `B i → B₀` boundedly in `L^∞(W)` for every open `W` with compact closure in
`Ω`, then `Ad(O i) B i → Ad(O₀) B₀` in `W^{j,d/m}_loc(Ω)`. -/
theorem MemWkpLoc.tendstoWkpLoc_conj (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E)
    (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (hOt : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ)
    (hBb : j = m → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.BoundedTendstoLp ∞ B B₀ l (μ.restrict W))
    (hB : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      ∀ᶠ i in l, TauCeti.MemWkp j (finrank ℝ E / m) W (B i) μ)
    (hB₀ : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp j (finrank ℝ E / m) W B₀ μ)
    (hBt : TauCeti.TendstoWkpLoc j (finrank ℝ E / m) Ω B B₀ l μ) :
    TauCeti.TendstoWkpLoc j (finrank ℝ E / m) Ω (fun i x => O i x * B i x * (O i x)⁻¹)
      (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) l μ := by
  refine TauCeti.tendstoWkpLoc_of_forall_isLipschitzDomain (by omega)
    ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hmd.le) fun _ V hVL hVb hV hVΩ => ?_
  exact MemWkp.tendstoWkp_conj hVL hVb hjk hkd hjm hm hmd
    (hO.mono fun _ hi => hi.memWkp_of_isCompact_closure hV hVΩ)
    (hO₀.memWkp_of_isCompact_closure hV hVΩ) (hOt.tendstoWkp hV hVΩ) (fun h => hBb h V hV hVΩ)
    (hB V hV hVΩ) (hB₀ V hV hVΩ) (hBt.tendstoWkp hV hVΩ)

end Conj

/-! ### Leibniz rules -/

/-- **The Leibniz rule for products with gauge transformations of class `G^{1,d}_loc`.** In
dimension `d ≥ 2`, if `O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,p}_loc(Ω)`, `p > 1`, have weak derivatives
`D` and `DB`, then `L(O, B)` has weak derivative `L(D, B) + L(O, DB)` for every bilinear `L`. This
applies to `O ∈ G^{k,d/k}_loc(Ω)` for `1 ≤ k ≤ d`, by
`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`. -/
theorem MemWkpLoc.hasWeakFDerivOn_bilin {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {B₀ : E → F}
    {p : ℝ≥0∞} (hp : 1 < p) (hd : 2 ≤ finrank ℝ E) (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O₀ μ)
    -- The domain of `L` carries the topology of the norm, as in the comment above.
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _) {D DB}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) (hDB : TauCeti.HasWeakFDerivOn μ Ω B₀ DB)
    (hB : TauCeti.MemW1pLoc p Ω B₀ μ) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x => L (O₀ x) (B₀ x)) fun x =>
      L.precompL E (D x) (B₀ x) + L.precompR E (O₀ x) (DB x) := by
  obtain ⟨r, q, hr, hrp, _, hBq⟩ := hB.exists_holderTriple_memLpLoc hp hd
  exact h.hasWeakFDerivOn_bilin_of_holderTriple hr L hD hDB (hB.mono_exponent hrp) hBq

/-- **The Leibniz rule for the adjoint action of `G^{1,d}_loc`.** In dimension `d ≥ 2`, let `p > 1`,
let `O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,p}_loc(Ω; M_n(𝕜))` have weak derivatives `D` and `DB`, and
let `D'` be a weak derivative of `Ad(O) B = O B O⁻¹`. Then
`∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere on `Ω`, where `O;v = (D v) O⁻¹`. This
applies to `O ∈ G^{k,d/k}_loc(Ω)` for `1 ≤ k ≤ d`, by
`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`. -/
theorem MemWkpLoc.ae_weakDeriv_conj {B₀ : E → Matrix n n 𝕜} {p : ℝ≥0∞} (hp : 1 < p)
    (hd : 2 ≤ finrank ℝ E) (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O₀ μ) {D DB D'}
    (hB : TauCeti.MemW1pLoc p Ω B₀ μ) (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D)
    (hDB : TauCeti.HasWeakFDerivOn μ Ω B₀ DB)
    (hD' : TauCeti.HasWeakFDerivOn μ Ω (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v = O₀ x * DB x v * (O₀ x)⁻¹ +
      (D x v * (O₀ x)⁻¹ * (O₀ x * B₀ x * (O₀ x)⁻¹) -
        O₀ x * B₀ x * (O₀ x)⁻¹ * (D x v * (O₀ x)⁻¹)) := by
  obtain ⟨r, q, hr, hrp, _, hBq⟩ := hB.exists_holderTriple_memLpLoc hp hd
  exact h.ae_weakDeriv_conj_of_holderTriple hr (hB.mono_exponent hrp) hBq hD hDB hD'

end ClosedSubgroup
