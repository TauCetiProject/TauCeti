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
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Bilinear
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Maurer–Cartan forms and the adjoint action on the critical gauge class

Let `G` be a closed subgroup of `U(n)` with Lie algebra `𝔤`, let `d` be the dimension of `E` and
`1 ≤ k < d`. For gauge transformations `O` of the critical class `G^{k,d/k}`
(`ClosedSubgroup.MemWkp`, `ClosedSubgroup.MemWkpLoc`) this file shows:

* the right and left Maurer–Cartan forms `O;v = (∂ᵥO) O⁻¹` and `O⁻¹ ∂ᵥO` are in `W^{k-1,d/k}`,
  depend continuously on `O`, and take values in `𝔤` almost everywhere;
* for `j < k`, the adjoint action `(O, B) ↦ Ad(O) B = O B O⁻¹` maps `G^{k,d/k} × W^{j,d/k}` to
  `W^{j,d/k}`, and it is jointly continuous. For `j = k` the same holds for bounded `B` with
  bounded convergence in `L^∞` (`TauCeti.BoundedTendstoLp`), which is weaker than convergence in
  `L^∞`. If `B` has values in `𝔤`, so does `Ad(O) B`;
* `∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere, for `B ∈ W^{1,d/k}_loc`, with `B`
  locally bounded if `k = 1`.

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
* `ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj_of_holderTriple`,
  `ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj_of_critical`: the Leibniz rule for the adjoint action.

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
  {j k : ℕ} {p : ℝ≥0∞} {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure] {l : Filter ι}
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
  h.inv.memWkp_bilin L hΩ hb (Nat.sub_le k 1) hk hkd (fun h => absurd h (by omega))
    (TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn (by simpa only [Nat.sub_add_cancel hk] using h.memWkp)
      hD)

/-- **Products of `O⁻¹` and the derivative of `O` are of class `W^{k-1,d/k}_loc`.** Let `1 ≤ k < d`
and let `O ∈ G^{k,d/k}_loc(Ω)` have weak derivative `D`. Then `L(O⁻¹, D) ∈ W^{k-1,d/k}(W)` for every
bilinear `L` and every open `W` with compact closure in `Ω`. -/
theorem MemWkpLoc.memWkp_bilin_inv_weakDeriv (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) W (fun x => L (O₀ x)⁻¹ (D x)) μ :=
  h.inv.memWkp_bilin L (Nat.sub_le k 1) hk hkd (fun h => absurd h (by omega))
    (fun _ hV hVΩ => TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using h.memWkp hV hVΩ)
      (hD.mono (subset_closure.trans hVΩ))) hW hWΩ

/-- **Products of `O⁻¹` and the derivative of `O` depend continuously on `O ∈ G^{k,d/k}`.** On a
bounded Lipschitz domain, let `1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}(Ω)`, with weak derivatives
`D i` and `D₀`, then `L((O i)⁻¹, D i) → L(O₀⁻¹, D₀)` in `W^{k-1,d/k}(Ω)` for every bilinear `L`. -/
theorem MemWkp.tendstoWkp_bilin_inv_weakDeriv (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ i, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ) (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ i, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i)) (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkp (k - 1) (finrank ℝ E / k) Ω (fun i x => L (O i x)⁻¹ (D i x))
      (fun x => L (O₀ x)⁻¹ (D₀ x)) l μ :=
  tendstoWkp_bilin L hΩ hb (Nat.sub_le k 1) hk hkd (fun i => (hO i).inv) hO₀.inv
    (tendstoWkp_inv hO hO₀ h) (fun h => absurd h (by omega))
    (fun i => TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using (hO i).memWkp) (hD i))
    (TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using hO₀.memWkp) hD₀)
    (TauCeti.TendstoWkp.of_hasWeakFDerivOn
      ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd.le)
      (by simpa only [Nat.sub_add_cancel hk] using h) (.of_forall hD) hD₀)

/-- **Products of `O⁻¹` and the derivative of `O` depend continuously on `O ∈ G^{k,d/k}_loc`.** Let
`1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)`, with weak derivatives `D i` and `D₀`, then
`L((O i)⁻¹, D i) → L(O₀⁻¹, D₀)` in `W^{k-1,d/k}_loc(Ω)` for every bilinear `L`. -/
theorem MemWkpLoc.tendstoWkpLoc_bilin_inv_weakDeriv (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ i, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ i, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i)) (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkpLoc (k - 1) (finrank ℝ E / k) Ω (fun i x => L (O i x)⁻¹ (D i x))
      (fun x => L (O₀ x)⁻¹ (D₀ x)) l μ :=
  tendstoWkpLoc_bilin L (Nat.sub_le k 1) hk hkd (fun i => (hO i).inv) hO₀.inv
    (tendstoWkpLoc_inv hO hO₀ h) (fun h => absurd h (by omega))
    (fun i _ hW hWΩ => TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using (hO i).memWkp hW hWΩ)
      ((hD i).mono (subset_closure.trans hWΩ)))
    (fun _ hW hWΩ => TauCeti.MemWkp.memWkp_of_hasWeakFDerivOn
      (by simpa only [Nat.sub_add_cancel hk] using hO₀.memWkp hW hWΩ)
      (hD₀.mono (subset_closure.trans hWΩ)))
    (TauCeti.TendstoWkpLoc.of_hasWeakFDerivOn
      ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd.le)
      (by simpa only [Nat.sub_add_cancel hk] using h) (.of_forall hD) hD₀)

end Bilin

/-- **The right Maurer–Cartan form is of class `W^{k-1,d/k}`.** On a bounded Lipschitz domain, let
`1 ≤ k < d` and let `O ∈ G^{k,d/k}(Ω)` have weak derivative `D`. Then the one-form
`v ↦ O;v = (∂ᵥO) O⁻¹` is in `W^{k-1,d/k}(Ω)`. -/
theorem MemWkp.memWkp_rightMaurerCartan (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) Ω
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D x) (O₀ x)⁻¹) μ :=
  MemWkp.memWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip
    hΩ hb hk hkd h hD

/-- **The right Maurer–Cartan form is of class `W^{k-1,d/k}_loc`.** Let `1 ≤ k < d` and let
`O ∈ G^{k,d/k}_loc(Ω)` have weak derivative `D`. Then the one-form `v ↦ O;v = (∂ᵥO) O⁻¹` is in
`W^{k-1,d/k}(W)` for every open `W` with compact closure in `Ω`. -/
theorem MemWkpLoc.memWkp_rightMaurerCartan (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp (k - 1) (finrank ℝ E / k) W
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D x) (O₀ x)⁻¹) μ :=
  MemWkpLoc.memWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip
    hk hkd h hD hW hWΩ

/-- **The right Maurer–Cartan form depends continuously on `O ∈ G^{k,d/k}`.** On a bounded
Lipschitz domain, let `1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}(Ω)`, then the one-forms
`v ↦ O;v = (∂ᵥO) O⁻¹` converge in `W^{k-1,d/k}(Ω)`. -/
theorem MemWkp.tendstoWkp_rightMaurerCartan (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ i, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ) (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ i, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i)) (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkp (k - 1) (finrank ℝ E / k) Ω
      (fun i x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D i x) (O i x)⁻¹)
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D₀ x) (O₀ x)⁻¹) l μ :=
  MemWkp.tendstoWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip
    hΩ hb hk hkd hO hO₀ h hD hD₀

/-- **The right Maurer–Cartan form depends continuously on `O ∈ G^{k,d/k}_loc`.** Let
`1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)`, then the one-forms `v ↦ O;v = (∂ᵥO) O⁻¹`
converge in `W^{k-1,d/k}_loc(Ω)`. -/
theorem MemWkpLoc.tendstoWkpLoc_rightMaurerCartan (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ i, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ i, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i)) (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkpLoc (k - 1) (finrank ℝ E / k) Ω
      (fun i x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D i x) (O i x)⁻¹)
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D₀ x) (O₀ x)⁻¹) l μ :=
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
    (hO : ∀ i, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ) (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ i, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i)) (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
    TauCeti.TendstoWkp (k - 1) (finrank ℝ E / k) Ω
      (fun i x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O i x)⁻¹ (D i x))
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E (O₀ x)⁻¹ (D₀ x)) l μ :=
  MemWkp.tendstoWkp_bilin_inv_weakDeriv ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E)
    hΩ hb hk hkd hO hO₀ h hD hD₀

/-- **The left Maurer–Cartan form depends continuously on `O ∈ G^{k,d/k}_loc`.** Let
`1 ≤ k < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)`, then the one-forms `v ↦ O⁻¹ ∂ᵥO`
converge in `W^{k-1,d/k}_loc(Ω)`. -/
theorem MemWkpLoc.tendstoWkpLoc_leftMaurerCartan (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ i, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ) {D : ι → _} {D₀}
    (hD : ∀ i, TauCeti.HasWeakFDerivOn μ Ω (O i) (D i)) (hD₀ : TauCeti.HasWeakFDerivOn μ Ω O₀ D₀) :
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
  (h.critical_of_le le_rfl hk hkd).ae_rightMaurerCartan_mem_matrixLieAlgebra (by simp) hD

/-- **The left Maurer–Cartan form is `𝔤`-valued.** Let `1 ≤ k ≤ d` and let `O ∈ G^{k,d/k}_loc(Ω)`
have weak derivative `D`. For almost every `x ∈ Ω`, the matrices `(O x)⁻¹ (D x v)` lie in the Lie
algebra of `G`. -/
theorem MemWkpLoc.ae_leftMaurerCartan_mem_matrixLieAlgebra_of_critical (hk : 1 ≤ k)
    (hkd : k ≤ finrank ℝ E) (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, (O₀ x)⁻¹ * D x v ∈ G.matrixLieAlgebra :=
  (h.critical_of_le le_rfl hk hkd).ae_leftMaurerCartan_mem_matrixLieAlgebra (by simp) hD

/-! ### The adjoint action -/

section Conj

variable {B : ι → E → Matrix n n 𝕜} {B₀ : E → Matrix n n 𝕜}

/-- **The adjoint action of `G^{k,d/k}` preserves `W^{j,d/k}`.** On a bounded Lipschitz domain, let
`1 ≤ k < d` and `j ≤ k`. If `O ∈ G^{k,d/k}(Ω)` and `B ∈ W^{j,d/k}(Ω; M_n(𝕜))`, with `B` bounded in
case `j = k`, then `Ad(O) B = O B O⁻¹ ∈ W^{j,d/k}(Ω; M_n(𝕜))`. -/
theorem MemWkp.memWkp_conj (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E))
    (hj : j ≤ k) (hk : 1 ≤ k) (hkd : k < finrank ℝ E) (hO : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (hB₀ : j = k → MemLp B₀ ∞ (μ.restrict Ω)) (hB : TauCeti.MemWkp j (finrank ℝ E / k) Ω B₀ μ) :
    TauCeti.MemWkp j (finrank ℝ E / k) Ω (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) μ :=
  hO.inv.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip hΩ hb hj hk hkd
    (fun h => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).memLp_of_bilin ∞ hO.memLp_top (hB₀ h))
    (hO.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hj hk hkd hB₀ hB)

/-- **The adjoint action of `G^{k,d/k}_loc` preserves `W^{j,d/k}_loc`.** Let `1 ≤ k < d` and
`j ≤ k`. If `O ∈ G^{k,d/k}_loc(Ω)` and `B ∈ W^{j,d/k}_loc(Ω; M_n(𝕜))`, with `B` locally bounded in
case `j = k`, then `Ad(O) B = O B O⁻¹ ∈ W^{j,d/k}_loc(Ω; M_n(𝕜))`. -/
theorem MemWkpLoc.memWkp_conj (hj : j ≤ k) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (hB₀ : j = k → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemLp B₀ ∞ (μ.restrict W))
    (hB : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp j (finrank ℝ E / k) W B₀ μ)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp j (finrank ℝ E / k) W (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) μ :=
  hO.inv.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip hj hk hkd
    (fun h V hV hVΩ => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).memLp_of_bilin ∞
      (hO.memWkp_of_isCompact_closure hV hVΩ).memLp_top (hB₀ h V hV hVΩ))
    (fun _ hV hVΩ =>
      hO.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hj hk hkd hB₀ hB hV hVΩ) hW hWΩ

/-- **The adjoint action is jointly continuous.** On a bounded Lipschitz domain, let `1 ≤ k < d` and
`j ≤ k`. If `O i → O₀` in `G^{k,d/k}(Ω)` and `B i → B₀` in `W^{j,d/k}(Ω; M_n(𝕜))`, and in case
`j = k` also `B i → B₀` boundedly in `L^∞(Ω)`, then `Ad(O i) B i → Ad(O₀) B₀` in `W^{j,d/k}(Ω)`. -/
theorem MemWkp.tendstoWkp_conj (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hj : j ≤ k) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ i, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ) (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (hOt : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ)
    (hBb : j = k → TauCeti.BoundedTendstoLp ∞ B B₀ l (μ.restrict Ω))
    (hB : ∀ i, TauCeti.MemWkp j (finrank ℝ E / k) Ω (B i) μ)
    (hB₀ : TauCeti.MemWkp j (finrank ℝ E / k) Ω B₀ μ)
    (hBt : TauCeti.TendstoWkp j (finrank ℝ E / k) Ω B B₀ l μ) :
    TauCeti.TendstoWkp j (finrank ℝ E / k) Ω (fun i x => O i x * B i x * (O i x)⁻¹)
      (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) l μ := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact tendstoWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip hΩ hb hj hk hkd
    (fun i => (hO i).inv) hO₀.inv (tendstoWkp_inv hO hO₀ hOt)
    (fun h => (boundedTendstoLp_top hO hO₀
      ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd.le) hb.measure_lt_top.ne hOt).bilin
        (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) le_top (hBb h))
    (fun i => (hO i).memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hj hk hkd
      (fun h => (hBb h).memLp i) (hB i))
    (hO₀.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hj hk hkd
      (fun h => (hBb h).memLp_lim) hB₀)
    (tendstoWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb hj hk hkd hO hO₀ hOt hBb hB
      hB₀ hBt)

/-- **The adjoint action is jointly continuous, locally.** Let `1 ≤ k < d` and `j ≤ k`. If
`O i → O₀` in `G^{k,d/k}_loc(Ω)` and `B i → B₀` in `W^{j,d/k}_loc(Ω; M_n(𝕜))`, and in case `j = k`
also `B i → B₀` boundedly in `L^∞(W)` for every open `W` with compact closure in `Ω`, then
`Ad(O i) B i → Ad(O₀) B₀` in `W^{j,d/k}_loc(Ω)`. -/
theorem MemWkpLoc.tendstoWkpLoc_conj (hj : j ≤ k) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ i, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (hOt : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ)
    (hBb : j = k → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.BoundedTendstoLp ∞ B B₀ l (μ.restrict W))
    (hB : ∀ i, ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp j (finrank ℝ E / k) W (B i) μ)
    (hB₀ : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp j (finrank ℝ E / k) W B₀ μ)
    (hBt : TauCeti.TendstoWkpLoc j (finrank ℝ E / k) Ω B B₀ l μ) :
    TauCeti.TendstoWkpLoc j (finrank ℝ E / k) Ω (fun i x => O i x * B i x * (O i x)⁻¹)
      (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) l μ :=
  tendstoWkpLoc_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip hj hk hkd
    (fun i => (hO i).inv) hO₀.inv (tendstoWkpLoc_inv hO hO₀ hOt)
    (fun h W hW hWΩ => by
      have : IsFiniteMeasure (μ.restrict (W : Set E)) :=
        isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hW.measure_ne_top)
      exact (boundedTendstoLp_top hO hO₀
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd.le) hOt hW hWΩ).bilin
          (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) le_top (hBb h W hW hWΩ))
    (fun i _ hW hWΩ => (hO i).memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hj hk hkd
      (fun h V hV hVΩ => (hBb h V hV hVΩ).memLp i) (hB i) hW hWΩ)
    (fun _ hW hWΩ => hO₀.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hj hk hkd
      (fun h V hV hVΩ => (hBb h V hV hVΩ).memLp_lim) hB₀ hW hWΩ)
    (tendstoWkpLoc_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hj hk hkd hO hO₀ hOt hBb hB hB₀
      hBt)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The adjoint action of a gauge transformation preserves functions with values in `𝔤`. -/
theorem MemWkpLoc.ae_conj_mem_matrixLieAlgebra (hO : G.MemWkpLoc k p Ω O₀ μ)
    (hB : ∀ᵐ x ∂μ.restrict Ω, B₀ x ∈ G.matrixLieAlgebra) :
    ∀ᵐ x ∂μ.restrict Ω, O₀ x * B₀ x * (O₀ x)⁻¹ ∈ G.matrixLieAlgebra := by
  filter_upwards [hO.ae_mem, hB] with x ⟨g, hg, hgx⟩ hx
  rw [← hgx, Matrix.UnitaryGroup.coe_nonsing_inv]
  exact G.mul_mul_star_mem_matrixLieAlgebra hg hx

/-- **The Leibniz rule for the adjoint action, almost everywhere.** Let `1/s + 1/t = 1/r` with
`r > 1`. Let `O ∈ G^{1,s}_loc(Ω)` and `B ∈ W^{1,r}_loc(Ω; M_n(𝕜)) ∩ Lᵗ_loc(Ω)` have weak derivatives
`D` and `DB`, and let `D'` be a weak derivative of `Ad(O) B = O B O⁻¹`. Then
`∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere on `Ω`, where `O;v = (D v) O⁻¹`. This
is the Sobolev counterpart of `TauCeti.fderiv_mul_mul_ringInverse_apply`. -/
theorem MemWkpLoc.ae_weakDeriv_conj_of_holderTriple {r s t : ℝ≥0∞} [ENNReal.HolderTriple s t r]
    (hr : 1 < r) (h : G.MemWkpLoc 1 s Ω O₀ μ) {D DB D'} (hB : TauCeti.MemW1pLoc r Ω B₀ μ)
    (hBt : TauCeti.MemLpLoc t Ω B₀ μ) (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D)
    (hDB : TauCeti.HasWeakFDerivOn μ Ω B₀ DB)
    (hD' : TauCeti.HasWeakFDerivOn μ Ω (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v = O₀ x * DB x v * (O₀ x)⁻¹ +
      (D x v * (O₀ x)⁻¹ * (O₀ x * B₀ x * (O₀ x)⁻¹) -
        O₀ x * B₀ x * (O₀ x)⁻¹ * (D x v * (O₀ x)⁻¹)) := by
  have hs : 1 < s := hr.trans_le (ENNReal.HolderTriple.le s t r)
  have hOB := h.hasWeakFDerivOn_bilin_of_holderTriple hr (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜))
    hD hDB hB hBt
  have hOBt : TauCeti.MemLpLoc t Ω
      (fun x => ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (O₀ x) (B₀ x)) μ :=
    (h.memLp_top.memLpLoc.clm_comp (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜))).clm_apply hBt
  have key := h.inv.hasWeakFDerivOn_bilin_of_holderTriple hr
    (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (h.hasWeakFDerivOn_inv hs hD) hOB
    (TauCeti.MemW1pLoc.bilin_of_holderTriple (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hr hD
      h.memLp_top.memLpLoc ((h.memW1pLoc le_rfl).memLpLoc_of_hasWeakFDerivOn hD) hB hBt)
    hOBt
  filter_upwards [hD'.ae_eq key, h.ae_mem] with x hx hOx v
  have hinv (M : Matrix n n 𝕜) : (O₀ x)⁻¹ * (O₀ x * M) = M :=
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_of_mem_image_coe_matrix hOx)
  rw [hx]
  simp only [Pi.inv_apply, add_apply, precompL_apply, precompR_apply, compL_apply, comp_apply,
    flip_apply, mul_apply', neg_apply, mulLeftRight_apply, Matrix.mul_neg, Matrix.add_mul,
    Matrix.mul_assoc, hinv]
  abel

/-- **The Leibniz rule for the adjoint action of the critical class.** Let `1 ≤ k < d`. Let
`O ∈ G^{k,d/k}_loc(Ω)` and `B ∈ W^{1,d/k}_loc(Ω; M_n(𝕜))` have weak derivatives `D` and `DB`, with
`B` locally bounded in case `k = 1`, and let `D'` be a weak derivative of `Ad(O) B = O B O⁻¹`. Then
`∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere on `Ω`, where `O;v = (D v) O⁻¹`. -/
theorem MemWkpLoc.ae_weakDeriv_conj_of_critical (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) {D DB D'}
    (hB : TauCeti.MemW1pLoc (finrank ℝ E / k) Ω B₀ μ) (hB₀ : k = 1 → TauCeti.MemLpLoc ∞ Ω B₀ μ)
    (hD : TauCeti.HasWeakFDerivOn μ Ω O₀ D) (hDB : TauCeti.HasWeakFDerivOn μ Ω B₀ DB)
    (hD' : TauCeti.HasWeakFDerivOn μ Ω (fun x => O₀ x * B₀ x * (O₀ x)⁻¹) D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v = O₀ x * DB x v * (O₀ x)⁻¹ +
      (D x v * (O₀ x)⁻¹ * (O₀ x * B₀ x * (O₀ x)⁻¹) -
        O₀ x * B₀ x * (O₀ x)⁻¹ * (D x v * (O₀ x)⁻¹)) := by
  have hr : (1 : ℝ≥0∞) < finrank ℝ E / k := ENNReal.one_lt_natCast_div_natCast_iff.2 hkd
  have h1 := h.critical_of_le le_rfl hk hkd.le
  -- By the Sobolev embedding, `B ∈ L^{d/(k-1)}_loc`.
  have hBt : TauCeti.MemLpLoc (finrank ℝ E / (k - 1 : ℕ)) Ω B₀ μ := by
    obtain rfl | hk1 := hk.eq_or_lt
    · simpa [ENNReal.div_zero (Nat.cast_ne_zero.2 (by omega : finrank ℝ E ≠ 0))] using hB₀ rfl
    · exact hB.memLpLoc_finrank_div_sub_one hk1 hkd.le
  have : ENNReal.HolderTriple ((finrank ℝ E : ℝ≥0∞) / (1 : ℕ)) (finrank ℝ E / (k - 1 : ℕ))
      (finrank ℝ E / k) := by
    simpa only [Nat.add_sub_cancel' hk] using
      ENNReal.HolderTriple.natCast_div (by omega : finrank ℝ E ≠ 0) 1 (k - 1)
  exact h1.ae_weakDeriv_conj_of_holderTriple hr hB hBt hD hDB hD'

end Conj

end ClosedSubgroup
