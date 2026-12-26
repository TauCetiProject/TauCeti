/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Group
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.MaurerCartan
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.GraphStep.Local
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding

/-!
# Gauge transformations of the critical class of order two

Let `G` be a closed subgroup of `U(n)` with Lie algebra `𝔤`, let `Ω` be an open subset of a real
inner product space `E` of finite dimension `d`, and let `O ∈ G^{2,d/2}_loc(Ω)`
(`ClosedSubgroup.MemWkpLoc`). These are the gauge transformations that act on connections of class
`W^{1,d/2}_loc`. By the critical embedding `ClosedSubgroup.MemWkpLoc.critical_of_le`, `O` lies in
`G^{1,d}_loc(Ω)`, and it is bounded, since its values are unitary. For `d ≥ 3` such maps multiply
`W^{1,d/2}_loc` (`ClosedSubgroup.MemWkpLoc.memW1pLoc_bilin`), although they need not be continuous.
It follows that the adjoint action `B ↦ Ad(O) B = O B O⁻¹` preserves `W^{1,d/2}_loc`. Its Leibniz
rule `∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]`, where `O;v = (∂ᵥO) O⁻¹`, is
`ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj`.

Products of elements of `G^{2,d/2}_loc(Ω)` are in `G^{2,d/2}_loc(Ω)`, and the right Maurer–Cartan
form `O;v` of an element is of class `W^{1,d/2}_loc`. These are the cases `k = 2` of
`ClosedSubgroup.MemWkpLoc.mul_of_critical` and `ClosedSubgroup.MemWkpLoc.memWkp_rightMaurerCartan`,
which treat `G^{k,d/k}_loc` for `1 ≤ k < d`.

The product and adjoint-action statements for a factor of class `W^{1,d/2}_loc` need only
`O ∈ G^{1,d}_loc(Ω)`, and are stated in that generality. The Maurer–Cartan form takes values in `𝔤`
almost everywhere (`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mem_matrixLieAlgebra`).

## Main results

* `ClosedSubgroup.memWkpLoc_two_iff`: `G^{2,p}_loc` consists of the elements of `G^{1,p}_loc` with
  derivative in `W^{1,p}_loc`.
* `ClosedSubgroup.MemWkpLoc.memW1pLoc_weakDeriv`: the derivative of an element of `G^{2,p}_loc` is
  in `W^{1,p}_loc`.
* `ClosedSubgroup.MemWkpLoc.memW1pLoc_bilin`: products of `O ∈ G^{1,d}_loc` with maps of class
  `W^{1,d/2}_loc`.
* `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_bilin`: the Leibniz rule for products of
  `O ∈ G^{1,d}_loc` with maps of class `W^{1,q}_loc`, `q > 1`.
* `ClosedSubgroup.MemWkpLoc.memW1pLoc_conj`: the adjoint action preserves `W^{1,d/2}_loc`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemmas 3.1
  and 3.4).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

-- As in `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`, weak derivatives of matrix-valued maps are
-- bound without a type ascription, so that their codomain carries the topology of the norm.

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {p : ℝ≥0∞}
  {Ω : Opens E} {O : E → Matrix n n 𝕜} {μ : Measure E}

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The weak derivative of an element of `G^{2,p}_loc(Ω)` is of class `W^{1,p}_loc(Ω)`. -/
theorem MemWkpLoc.memW1pLoc_weakDeriv (h : G.MemWkpLoc 2 p Ω O μ) {D}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) : TauCeti.MemW1pLoc p Ω D μ :=
  TauCeti.memW1pLoc_iff_forall_memWkp_one.2 fun _ hW hWΩ =>
    (h.memWkp hW hWΩ).memWkp_of_hasWeakFDerivOn (hD.mono (subset_closure.trans hWΩ))

/-- A map `O` with weak derivative `D` on `Ω` lies in `G^{2,p}_loc(Ω)` exactly when `O` lies in
`G^{1,p}_loc(Ω)` and `D` is of class `W^{1,p}_loc(Ω)`. -/
theorem memWkpLoc_two_iff {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    G.MemWkpLoc 2 p Ω O μ ↔ G.MemWkpLoc 1 p Ω O μ ∧ TauCeti.MemW1pLoc p Ω D μ := by
  refine ⟨fun h => ⟨h.of_le one_le_two, h.memW1pLoc_weakDeriv hD⟩, fun ⟨h, hD₁⟩ =>
    memWkpLoc_iff.2 ⟨fun W hW hWΩ => ?_, h.ae_mem⟩⟩
  exact (hD.mono (subset_closure.trans hWΩ)).memWkp_succ (k := 1) (h.memWkp hW hWΩ).memLp
    (hD₁.memWkp_one hW hWΩ)

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-! ### Products with maps of class `W^{1,d/2}_loc` -/

section Bilin

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {B : E → F}

-- The domain of `L` carries the topology of the norm, as in the comment above; the plain
-- `Matrix n n 𝕜 →L[ℝ] F →L[ℝ] H` would elaborate with the product topology of the matrices.

/-- **Gauge transformations in `G^{1,d}_loc` multiply `W^{1,d/2}_loc`.** In dimension `d ≥ 3`, if
`O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,d/2}_loc(Ω)`, then `L(O, B) ∈ W^{1,d/2}_loc(Ω)` for every
bilinear `L`. -/
theorem MemWkpLoc.memW1pLoc_bilin (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    (hd : 3 ≤ finrank ℝ E)
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _)
    (hB : TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω B μ) :
    TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω (fun x => L (O x) (B x)) μ :=
  TauCeti.memW1pLoc_iff_forall_memWkp_one.2 fun _ hW hWΩ =>
    MemWkpLoc.memWkp_bilin L (k := 1) (m := 2) le_rfl (by omega) one_le_two one_le_two hd
      (by simpa only [Nat.cast_one, div_one] using h) (fun h => absurd h (by omega))
      (fun _ hV hVΩ => hB.memWkp_one hV hVΩ) hW hWΩ

/-- **The Leibniz rule for critical gauge transformations.** In dimension `d ≥ 2`, if
`O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,q}_loc(Ω)`, `q > 1`, have weak derivatives `D` and `DB`, then
`L(O, B)` has weak derivative `L(D, B) + L(O, DB)`. -/
theorem MemWkpLoc.hasWeakFDerivOn_bilin {q : ℝ≥0∞} (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    (hq : 1 < q) (hd : 2 ≤ finrank ℝ E)
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _) {D DB}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hDB : TauCeti.HasWeakFDerivOn μ Ω B DB)
    (hB : TauCeti.MemW1pLoc q Ω B μ) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x => L (O x) (B x)) fun x =>
      L.precompL E (D x) (B x) + L.precompR E (O x) (DB x) := by
  obtain ⟨r, t, hr, hrq, _, hBt⟩ := hB.exists_holderTriple_memLpLoc hq hd
  exact h.hasWeakFDerivOn_bilin_of_holderTriple hr L hD hDB (hB.mono_exponent hrq) hBt

end Bilin

/-! ### The adjoint action -/

/-- **The adjoint action preserves `W^{1,d/2}_loc`.** In dimension `d ≥ 3`, if
`O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,d/2}_loc(Ω; M_n(𝕜))`, then
`Ad(O) B = O B O⁻¹ ∈ W^{1,d/2}_loc(Ω; M_n(𝕜))`. -/
theorem MemWkpLoc.memW1pLoc_conj (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) {B : E → Matrix n n 𝕜}
    (hB : TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω B μ) :
    TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω (fun x => O x * B x * (O x)⁻¹) μ :=
  TauCeti.memW1pLoc_iff_forall_memWkp_one.2 fun _ hW hWΩ =>
    MemWkpLoc.memWkp_conj (k := 1) (m := 2) le_rfl (by omega) one_le_two one_le_two hd
      (by simpa only [Nat.cast_one, div_one] using h) (fun h => absurd h (by omega))
      (fun _ hV hVΩ => hB.memWkp_one hV hVΩ) hW hWΩ

end ClosedSubgroup
