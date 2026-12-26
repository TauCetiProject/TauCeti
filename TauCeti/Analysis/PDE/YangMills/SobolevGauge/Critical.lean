/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Group
public import TauCeti.Analysis.Sobolev.GraphStep.Convergence
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Function.Lp.BoundedConvergence
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.CriticalProduct
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Continuity of the group operations on the critical gauge class

Let `G` be a closed subgroup of `U(n)`, let `d` be the dimension of `E` and `1 ≤ k < d`. This file
shows that the gauge transformations of the critical class `G^{k,d/k}` (`ClosedSubgroup.MemWkp`,
`ClosedSubgroup.MemWkpLoc`) form a topological group that acts continuously on Sobolev functions,
although its elements need not be continuous:

* `G^{k,d/k} ⊆ G^{j,d/j}` for `1 ≤ j ≤ k`, and the inclusion is continuous;
* products and inverses of elements of `G^{k,d/k}` are in `G^{k,d/k}`, and both operations are
  continuous;
* for `j ≤ k ≤ d` and `j < m < d`, bilinear products `(O, B) ↦ L(O, B)` map `G^{k,d/k} × W^{j,d/m}`
  to `W^{j,d/m}` continuously. For `j = m` the same holds for bounded `B` with bounded convergence
  in `L^∞` (`TauCeti.BoundedTendstoLp`), which is weaker than convergence in `L^∞`.

Everything is proved on bounded Lipschitz domains, and for the local classes on arbitrary open
sets. Continuity is expressed for families along an arbitrary filter (`TauCeti.TendstoWkp`,
`TauCeti.TendstoWkpLoc`).

The matrix-valued maps `O` are bounded, since their values are unitary, and a family that converges
in `Lᵖ` therefore converges boundedly in `L^∞` (`ClosedSubgroup.MemWkp.boundedTendstoLp_top`). All
statements follow from this and from the products of Sobolev functions at critical exponents
(`TauCeti.TendstoWkp.bilin_of_critical`). The Maurer–Cartan forms and the adjoint action are in
`TauCeti.Analysis.PDE.YangMills.SobolevGauge.MaurerCartan`.

## Main results

* `ClosedSubgroup.MemWkp.critical_of_le`, `ClosedSubgroup.MemWkp.tendstoWkp_critical_of_le` and
  their local forms: the critical embeddings and their continuity.
  `ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank` is the case `G^{k,d/k}_loc ⊆ G^{1,d}_loc`.
* `ClosedSubgroup.MemWkp.memWkp_bilin`, `ClosedSubgroup.MemWkp.tendstoWkp_bilin` and their local
  forms: bilinear products of an element of `G^{k,d/k}` with a function in `W^{j,d/m}`.
* `ClosedSubgroup.MemWkp.mul_of_critical`, `ClosedSubgroup.MemWkp.tendstoWkp_mul`,
  `ClosedSubgroup.MemWkp.tendstoWkp_inv` and their local forms: the group operations.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemmas 3.1
  and 3.3).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace ClosedSubgroup

-- As in `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`, weak derivatives of matrix-valued maps are
-- bound without a type ascription, so that their codomain carries the topology of the norm.

variable {n 𝕜 E E' ι : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {j k m : ℕ} {p : ℝ≥0∞} {Ω : Opens E}
  {μ : Measure E} {l : Filter ι} {O O' : ι → E → Matrix n n 𝕜} {O₀ O₀' O₁ O₂ : E → Matrix n n 𝕜}

/-! ### Bounded convergence and inverses -/

section NormedSpace

variable [NormedSpace ℝ E]

/-- **Convergent families of gauge transformations converge boundedly.** On an open set of finite
measure, let `p ≥ 1` and let the `O i` lie eventually in `G^{k,p}(Ω)`. If they converge in
`W^{k,p}(Ω)` to an element of `G^{k,p}(Ω)`, then they converge boundedly in `L^∞(Ω)`: they are
eventually uniformly bounded, and converge in every finite `Lʳ(Ω)`. -/
theorem MemWkp.boundedTendstoLp_top [FiniteDimensional ℝ E] (hO : ∀ᶠ i in l, G.MemWkp k p Ω (O i) μ)
    (hO₀ : G.MemWkp k p Ω O₀ μ) (hp : 1 ≤ p) (hΩ : μ Ω ≠ ∞)
    (h : TauCeti.TendstoWkp k p Ω O O₀ l μ) :
    TauCeti.BoundedTendstoLp ∞ O O₀ l (μ.restrict Ω) := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  refine TauCeti.boundedTendstoLp_top_of_tendsto hp (hO.mono fun _ hi => hi.memLp_top)
    hO₀.memLp_top ⟨ENNReal.ofReal √(Fintype.card n), ENNReal.ofReal_ne_top, hO.mono fun i hi => ?_⟩
    h.tendsto_eLpNorm
  exact (eLpNorm_exponent_top hi.memLp_top.aestronglyMeasurable).trans_le
    (eLpNormEssSup_le_of_ae_bound (hi.ae_norm_eq.mono fun _ hx => hx.le))

/-- **Convergent families of gauge transformations converge boundedly, locally.** Let `p ≥ 1` and
let the `O i` lie eventually in `G^{k,p}_loc(Ω)`. If they converge in `W^{k,p}_loc(Ω)` to an element
of `G^{k,p}_loc(Ω)`, then they converge boundedly in `L^∞(W)` for every open `W` with compact
closure in `Ω`. -/
theorem MemWkpLoc.boundedTendstoLp_top [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ]
    (hO : ∀ᶠ i in l, G.MemWkpLoc k p Ω (O i) μ) (hO₀ : G.MemWkpLoc k p Ω O₀ μ) (hp : 1 ≤ p)
    (h : TauCeti.TendstoWkpLoc k p Ω O O₀ l μ) {W : Opens E}
    (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.BoundedTendstoLp ∞ O O₀ l (μ.restrict W) :=
  MemWkp.boundedTendstoLp_top (hO.mono fun _ hi => hi.memWkp_of_isCompact_closure hW hWΩ)
    (hO₀.memWkp_of_isCompact_closure hW hWΩ) hp
    (measure_ne_top_of_subset subset_closure hW.measure_ne_top) (h.tendstoWkp hW hWΩ)

/-- **Inversion is continuous on `G^{k,p}`**, for all `k` and `p`. -/
theorem MemWkp.tendstoWkp_inv (hO : ∀ᶠ i in l, G.MemWkp k p Ω (O i) μ) (hO₀ : G.MemWkp k p Ω O₀ μ)
    (h : TauCeti.TendstoWkp k p Ω O O₀ l μ) :
    TauCeti.TendstoWkp k p Ω (fun i => (O i)⁻¹) O₀⁻¹ l μ := by
  have hstar : TauCeti.TendstoWkp k p Ω (fun i x => star (O i x)) (fun x => star (O₀ x)) l μ :=
    -- `starL' ℝ` is `star` by definition. `simp only [starL'_apply]` does not rewrite here, since
    -- `clm_comp` uses the norm topology of the matrices and `starL' ℝ` their product topology.
    h.clm_comp (starL' ℝ : Matrix n n 𝕜 ≃L[ℝ] Matrix n n 𝕜).toContinuousLinearMap
  exact hstar.congr_ae (hO.mono fun _ hi => G.star_ae_eq_inv hi.ae_mem)
    (G.star_ae_eq_inv hO₀.ae_mem)

/-- **Inversion is continuous on `G^{k,p}_loc`**, for all `k` and `p`. -/
theorem MemWkpLoc.tendstoWkpLoc_inv (hO : ∀ᶠ i in l, G.MemWkpLoc k p Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k p Ω O₀ μ) (h : TauCeti.TendstoWkpLoc k p Ω O O₀ l μ) :
    TauCeti.TendstoWkpLoc k p Ω (fun i => (O i)⁻¹) O₀⁻¹ l μ := by
  have hstar : TauCeti.TendstoWkpLoc k p Ω (fun i x => star (O i x)) (fun x => star (O₀ x))
      l μ :=
    -- `starL' ℝ` is `star` by definition. `simp only [starL'_apply]` does not rewrite here, since
    -- `clm_comp` uses the norm topology of the matrices and `starL' ℝ` their product topology.
    h.clm_comp (starL' ℝ : Matrix n n 𝕜 ≃L[ℝ] Matrix n n 𝕜).toContinuousLinearMap
  exact hstar.congr_ae (hO.mono fun _ hi => G.star_ae_eq_inv hi.ae_mem)
    (G.star_ae_eq_inv hO₀.ae_mem)

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-! ### The critical embeddings -/

/-- **The critical embedding `G^{k,d/k} ⊆ G^{j,d/j}`**, `1 ≤ j ≤ k ≤ d`, on a bounded Lipschitz
domain in dimension `d`. -/
theorem MemWkp.critical_of_le (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hj : 1 ≤ j) (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E)
    (hO : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ) : G.MemWkp j (finrank ℝ E / j) Ω O₀ μ :=
  memWkp_iff.2 ⟨by
    simpa only [Nat.add_zero] using TauCeti.MemWkp.critical_of_le (a := 0) hΩ hb hjk hj hkd
      (fun _ => hO.memLp_top) (by simpa only [Nat.add_zero] using hO.memWkp), hO.ae_mem⟩

/-- **The critical embedding `G^{k,d/k}_loc ⊆ G^{j,d/j}_loc`**, `1 ≤ j ≤ k ≤ d`, in dimension
`d`. -/
theorem MemWkpLoc.critical_of_le (hj : 1 ≤ j) (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E)
    (hO : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) : G.MemWkpLoc j (finrank ℝ E / j) Ω O₀ μ := by
  refine memWkpLoc_iff.2 ⟨fun _ hW hWΩ => ?_, hO.ae_mem⟩
  simpa only [Nat.add_zero] using TauCeti.memWkp_critical_of_le_of_forall (a := 0) hjk hj hkd
    (fun _ _ hV hVΩ => (hO.memWkp_of_isCompact_closure hV hVΩ).memLp_top)
    (by simpa only [Nat.add_zero] using fun W hW hWΩ => hO.memWkp (W := W) hW hWΩ) hW hWΩ

/-- **The critical embedding `G^{k,d/k}_loc ⊆ G^{1,d}_loc`**, `1 ≤ k ≤ d`, in dimension `d`. This is
`ClosedSubgroup.MemWkpLoc.critical_of_le` for `j = 1`, with the exponent `d / 1` written as `d`. -/
theorem MemWkpLoc.memWkpLoc_one_finrank (hk : 1 ≤ k) (hkd : k ≤ finrank ℝ E)
    (hO : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ) : G.MemWkpLoc 1 (finrank ℝ E) Ω O₀ μ := by
  simpa only [Nat.cast_one, div_one] using hO.critical_of_le le_rfl hk hkd

/-- **The critical embedding `G^{k,d/k} ⊆ G^{j,d/j}` is continuous**, `1 ≤ j ≤ k ≤ d`, on a bounded
Lipschitz domain in dimension `d`. -/
theorem MemWkp.tendstoWkp_critical_of_le (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hj : 1 ≤ j) (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ) :
    TauCeti.TendstoWkp j (finrank ℝ E / j) Ω O O₀ l μ := by
  simpa only [Nat.add_zero] using
    TauCeti.TendstoWkp.critical_of_le (a := 0) hΩ hb hjk hj hkd
      (fun _ => boundedTendstoLp_top hO hO₀
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd) hb.measure_lt_top.ne h)
      (by simpa only [Nat.add_zero] using hO.mono fun _ hi => hi.memWkp)
      (by simpa only [Nat.add_zero] using hO₀.memWkp) (by simpa only [Nat.add_zero] using h)

/-- **The critical embedding `G^{k,d/k}_loc ⊆ G^{j,d/j}_loc` is continuous**, `1 ≤ j ≤ k ≤ d`, in
dimension `d`. -/
theorem MemWkpLoc.tendstoWkpLoc_critical_of_le (hj : 1 ≤ j) (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ) :
    TauCeti.TendstoWkpLoc j (finrank ℝ E / j) Ω O O₀ l μ := by
  simpa only [Nat.add_zero] using
    TauCeti.TendstoWkpLoc.critical_of_le (a := 0) hjk hj hkd
      (fun _ _ hW hWΩ => boundedTendstoLp_top hO hO₀
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd) h hW hWΩ)
      (by simpa only [Nat.add_zero] using fun W hW hWΩ =>
        hO.mono fun _ hi => hi.memWkp (W := W) hW hWΩ)
      (by simpa only [Nat.add_zero] using fun W hW hWΩ => hO₀.memWkp (W := W) hW hWΩ)
      (by simpa only [Nat.add_zero] using h)

/-! ### Bilinear products with Sobolev functions -/

section Bilin

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {B : ι → E → F} {B₀ : E → F}

-- The domain of `L` carries the topology of the norm, as in the comment above; the plain
-- `Matrix n n 𝕜 →L[ℝ] F →L[ℝ] H` would elaborate with the product topology of the matrices.

/-- **Gauge transformations in `G^{k,d/k}` multiply `W^{j,d/m}`.** On a bounded Lipschitz domain,
let `j ≤ k ≤ d` and `j ≤ m` with `1 ≤ m < d`. If `O ∈ G^{k,d/k}(Ω)` and `B ∈ W^{j,d/m}(Ω)`, with `B`
bounded in case `j = m`, then `L(O, B) ∈ W^{j,d/m}(Ω)` for every bilinear `L`. -/
theorem MemWkp.memWkp_bilin
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E)) (hjk : j ≤ k)
    (hkd : k ≤ finrank ℝ E) (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
    (hO : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (hB₀ : j = m → MemLp B₀ ∞ (μ.restrict Ω)) (hB : TauCeti.MemWkp j (finrank ℝ E / m) Ω B₀ μ) :
    TauCeti.MemWkp j (finrank ℝ E / m) Ω (fun x => L (O₀ x) (B₀ x)) μ := by
  have hj : j + (m - j) = m := by omega
  simpa only [Nat.add_zero, hj] using
    TauCeti.MemWkp.bilin_of_critical (m := j) (n₁ := k) (n₂ := j) (a := 0) (b := m - j) L hΩ hb hjk
      le_rfl (by omega) (by omega) (by omega) (by omega) (fun _ => hO.memLp_top)
      (fun h => hB₀ (by omega)) (by simpa only [Nat.add_zero] using hO.memWkp)
      (by simpa only [hj] using hB)

/-- **The product `G^{k,d/k} × W^{j,d/m} → W^{j,d/m}` is continuous.** On a bounded Lipschitz
domain, let `j ≤ k ≤ d` and `j ≤ m` with `1 ≤ m < d`. If `O i → O₀` in `G^{k,d/k}(Ω)` and `B i → B₀`
in `W^{j,d/m}(Ω)`, and in case `j = m` also `B i → B₀` boundedly in `L^∞(Ω)`, then
`L(O i, B i) → L(O₀, B₀)` in `W^{j,d/m}(Ω)` for every bilinear `L`. -/
theorem MemWkp.tendstoWkp_bilin
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E)) (hjk : j ≤ k)
    (hkd : k ≤ finrank ℝ E) (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (hOt : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ)
    (hBb : j = m → TauCeti.BoundedTendstoLp ∞ B B₀ l (μ.restrict Ω))
    (hB : ∀ᶠ i in l, TauCeti.MemWkp j (finrank ℝ E / m) Ω (B i) μ)
    (hB₀ : TauCeti.MemWkp j (finrank ℝ E / m) Ω B₀ μ)
    (hBt : TauCeti.TendstoWkp j (finrank ℝ E / m) Ω B B₀ l μ) :
    TauCeti.TendstoWkp j (finrank ℝ E / m) Ω (fun i x => L (O i x) (B i x))
      (fun x => L (O₀ x) (B₀ x)) l μ := by
  have hj : j + (m - j) = m := by omega
  simpa only [Nat.add_zero, hj] using
    TauCeti.TendstoWkp.bilin_of_critical (m := j) (n₁ := k) (n₂ := j) (a := 0) (b := m - j) L hΩ hb
      hjk le_rfl (by omega) (by omega) (by omega) (by omega)
      (fun _ => boundedTendstoLp_top hO hO₀
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd) hb.measure_lt_top.ne hOt)
      (fun h => hBb (by omega)) (by simpa only [Nat.add_zero] using hO.mono fun _ hi => hi.memWkp)
      (by simpa only [Nat.add_zero] using hO₀.memWkp) (by simpa only [hj] using hB)
      (by simpa only [hj] using hB₀) (by simpa only [Nat.add_zero] using hOt)
      (by simpa only [hj] using hBt)

/-- **Gauge transformations in `G^{k,d/k}_loc` multiply `W^{j,d/m}_loc`.** Let `j ≤ k ≤ d` and
`j ≤ m` with `1 ≤ m < d`. If `O ∈ G^{k,d/k}_loc(Ω)` and `B ∈ W^{j,d/m}_loc(Ω)`, with `B` locally
bounded in case `j = m`, then `L(O, B) ∈ W^{j,d/m}_loc(Ω)` for every bilinear `L`. -/
theorem MemWkpLoc.memWkp_bilin
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _)
    (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E) (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
    (hO : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (hB₀ : j = m → ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemLp B₀ ∞ (μ.restrict W))
    (hB : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp j (finrank ℝ E / m) W B₀ μ)
    {W : Opens E} (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp j (finrank ℝ E / m) W (fun x => L (O₀ x) (B₀ x)) μ := by
  have hj : j + (m - j) = m := by omega
  simpa only [Nat.add_zero, hj] using
    TauCeti.memWkp_bilin_of_critical_of_forall (m := j) (n₁ := k) (n₂ := j) (a := 0) (b := m - j) L
      hjk le_rfl (by omega) (by omega) (by omega) (by omega)
      (fun _ W hW hWΩ => (hO.memWkp_of_isCompact_closure hW hWΩ).memLp_top)
      (fun h => hB₀ (by omega))
      (by simpa only [Nat.add_zero] using fun W hW hWΩ => hO.memWkp (W := W) hW hWΩ)
      (by simpa only [hj] using hB) hW hWΩ

/-- **The product `G^{k,d/k}_loc × W^{j,d/m}_loc → W^{j,d/m}_loc` is continuous.** Let `j ≤ k ≤ d`
and `j ≤ m` with `1 ≤ m < d`. If `O i → O₀` in `G^{k,d/k}_loc(Ω)` and `B i → B₀` in
`W^{j,d/m}_loc(Ω)`, and in case `j = m` also `B i → B₀` boundedly in `L^∞(W)` for every open `W`
with compact closure in `Ω`, then `L(O i, B i) → L(O₀, B₀)` in `W^{j,d/m}_loc(Ω)` for every bilinear
`L`. -/
theorem MemWkpLoc.tendstoWkpLoc_bilin
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _)
    (hjk : j ≤ k) (hkd : k ≤ finrank ℝ E) (hjm : j ≤ m) (hm : 1 ≤ m) (hmd : m < finrank ℝ E)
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
    TauCeti.TendstoWkpLoc j (finrank ℝ E / m) Ω (fun i x => L (O i x) (B i x))
      (fun x => L (O₀ x) (B₀ x)) l μ := by
  have hj : j + (m - j) = m := by omega
  simpa only [Nat.add_zero, hj] using
    TauCeti.TendstoWkpLoc.bilin_of_critical (m := j) (n₁ := k) (n₂ := j) (a := 0) (b := m - j) L hjk
      le_rfl (by omega) (by omega) (by omega) (by omega)
      (fun _ _ hW hWΩ => MemWkpLoc.boundedTendstoLp_top hO hO₀
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd) hOt hW hWΩ)
      (fun h => hBb (by omega))
      (by simpa only [Nat.add_zero] using fun W hW hWΩ =>
        hO.mono fun _ hi => hi.memWkp (W := W) hW hWΩ)
      (by simpa only [Nat.add_zero] using fun W hW hWΩ => hO₀.memWkp (W := W) hW hWΩ)
      (by simpa only [hj] using hB) (by simpa only [hj] using hB₀)
      (by simpa only [Nat.add_zero] using hOt) (by simpa only [hj] using hBt)

end Bilin

/-! ### Products -/

/-- **Products in `G^{k,d/k}`.** On a bounded Lipschitz domain, if `1 ≤ k < d` and
`O₁, O₂ ∈ G^{k,d/k}(Ω)`, then `O₁ O₂ ∈ G^{k,d/k}(Ω)`. -/
theorem MemWkp.mul_of_critical (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h₁ : G.MemWkp k (finrank ℝ E / k) Ω O₁ μ) (h₂ : G.MemWkp k (finrank ℝ E / k) Ω O₂ μ) :
    G.MemWkp k (finrank ℝ E / k) Ω (O₁ * O₂) μ :=
  memWkp_iff.2 ⟨by
    simpa only [mul_apply', Pi.mul_def] using
      h₁.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb le_rfl hkd.le le_rfl hk hkd
        (fun _ => h₂.memLp_top) h₂.memWkp, G.ae_mul_mem_image h₁.ae_mem h₂.ae_mem⟩

/-- **Products in `G^{k,d/k}_loc`.** If `1 ≤ k < d` and `O₁, O₂ ∈ G^{k,d/k}_loc(Ω)`, then
`O₁ O₂ ∈ G^{k,d/k}_loc(Ω)`. -/
theorem MemWkpLoc.mul_of_critical (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h₁ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₁ μ) (h₂ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₂ μ) :
    G.MemWkpLoc k (finrank ℝ E / k) Ω (O₁ * O₂) μ :=
  memWkpLoc_iff.2 ⟨fun _ hW hWΩ => by
    simpa only [mul_apply', Pi.mul_def] using
      h₁.memWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) le_rfl hkd.le le_rfl hk hkd
        (fun _ _ hV hVΩ => (h₂.memWkp_of_isCompact_closure hV hVΩ).memLp_top)
        (fun _ hV hVΩ => h₂.memWkp hV hVΩ) hW hWΩ, G.ae_mul_mem_image h₁.ae_mem h₂.ae_mem⟩

/-- **Multiplication is continuous on `G^{k,d/k}`.** On a bounded Lipschitz domain, let
`1 ≤ k < d`. If `O i → O₀` and `O' i → O₀'` in `G^{k,d/k}(Ω)`, then `O i O' i → O₀ O₀'` in
`G^{k,d/k}(Ω)`. -/
theorem MemWkp.tendstoWkp_mul (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : IsBounded (Ω : Set E)) (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkp k (finrank ℝ E / k) Ω O₀ μ)
    (hO' : ∀ᶠ i in l, G.MemWkp k (finrank ℝ E / k) Ω (O' i) μ)
    (hO₀' : G.MemWkp k (finrank ℝ E / k) Ω O₀' μ)
    (h : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O O₀ l μ)
    (h' : TauCeti.TendstoWkp k (finrank ℝ E / k) Ω O' O₀' l μ) :
    TauCeti.TendstoWkp k (finrank ℝ E / k) Ω (fun i => O i * O' i) (O₀ * O₀') l μ := by
  simpa only [mul_apply', Pi.mul_def] using
    tendstoWkp_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hΩ hb le_rfl hkd.le le_rfl hk hkd
      hO hO₀ h
      (fun _ => boundedTendstoLp_top hO' hO₀'
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd.le) hb.measure_lt_top.ne h')
      (hO'.mono fun _ hi => hi.memWkp) hO₀'.memWkp h'

/-- **Multiplication is continuous on `G^{k,d/k}_loc`.** Let `1 ≤ k < d`. If `O i → O₀` and
`O' i → O₀'` in `G^{k,d/k}_loc(Ω)`, then `O i O' i → O₀ O₀'` in `G^{k,d/k}_loc(Ω)`. -/
theorem MemWkpLoc.tendstoWkpLoc_mul (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (hO : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O i) μ)
    (hO₀ : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀ μ)
    (hO' : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O' i) μ)
    (hO₀' : G.MemWkpLoc k (finrank ℝ E / k) Ω O₀' μ)
    (h : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O O₀ l μ)
    (h' : TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω O' O₀' l μ) :
    TauCeti.TendstoWkpLoc k (finrank ℝ E / k) Ω (fun i => O i * O' i) (O₀ * O₀') l μ := by
  simpa only [mul_apply', Pi.mul_def] using
    tendstoWkpLoc_bilin (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) le_rfl hkd.le le_rfl hk hkd hO
      hO₀ h
      (fun _ _ hW hWΩ => boundedTendstoLp_top hO' hO₀'
        ((ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd.le) h' hW hWΩ)
      (fun _ hW hWΩ => hO'.mono fun _ hi => hi.memWkp hW hWΩ)
      (fun _ hW hWΩ => hO₀'.memWkp hW hWΩ) h'

end ClosedSubgroup
