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
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Bilinear
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Gauge transformations of the critical class of order two

Let `G` be a closed subgroup of `U(n)` with Lie algebra `𝔤`, let `Ω` be an open subset of a real
inner product space `E` of finite dimension `d`, and let `O ∈ G^{2,d/2}_loc(Ω)`
(`ClosedSubgroup.MemWkpLoc`). These are the gauge transformations that act on connections of class
`W^{1,d/2}_loc`. By the critical Sobolev embedding of its derivative, `O` lies in `G^{1,d}_loc(Ω)`,
and it is bounded, since its values are unitary. For `d ≥ 3` such maps multiply `W^{1,d/2}_loc`
(`TauCeti.MemW1pLoc.bilin_of_finrank`), although they need not be continuous. It follows that:

* products of elements of `G^{2,d/2}_loc(Ω)` are in `G^{2,d/2}_loc(Ω)`;
* the right Maurer–Cartan form `O;v = (∂ᵥO) O⁻¹` is of class `W^{1,d/2}_loc`;
* the adjoint action `B ↦ Ad(O) B = O B O⁻¹` preserves `W^{1,d/2}_loc`, with
  `∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere.

The first two statements are the case `k = 2` of those for `G^{k,d/k}_loc`, `1 ≤ k < d`, in
`TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical` and
`TauCeti.Analysis.PDE.YangMills.SobolevGauge.MaurerCartan`.

The product and adjoint-action statements for a factor of class `W^{1,d/2}_loc` need only
`O ∈ G^{1,d}_loc(Ω)`, and are stated in that generality. The Maurer–Cartan form takes values in `𝔤`
almost everywhere (`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mem_matrixLieAlgebra`).

## Main results

* `ClosedSubgroup.MemWkpLoc.memW1pLoc_weakDeriv`, `ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`:
  the derivative is in `W^{1,p}_loc`, and `G^{2,d/2}_loc ⊆ G^{1,d}_loc`.
* `ClosedSubgroup.MemWkpLoc.memW1pLoc_bilin`, `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_bilin`:
  products of `O ∈ G^{1,d}_loc` with maps of class `W^{1,d/2}_loc`.
* `ClosedSubgroup.MemWkpLoc.mul_of_finrank`: products in `G^{2,d/2}_loc`.
* `ClosedSubgroup.MemWkpLoc.memW1pLoc_rightMaurerCartan`: regularity of the Maurer–Cartan form.
* `ClosedSubgroup.MemWkpLoc.memW1pLoc_conj`, `ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj`: the
  adjoint action and its Leibniz rule.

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
  {Ω : Opens E} {O O₁ O₂ : E → Matrix n n 𝕜} {μ : Measure E}

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The weak derivative of an element of `G^{2,p}_loc(Ω)` is of class `W^{1,p}_loc(Ω)`. -/
theorem MemWkpLoc.memW1pLoc_weakDeriv (h : G.MemWkpLoc 2 p Ω O μ) {D}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) : TauCeti.MemW1pLoc p Ω D μ :=
  TauCeti.memW1pLoc_iff_forall_memWkp_one.2 fun _ hW hWΩ =>
    (h.memWkp hW hWΩ).memWkp_of_hasWeakFDerivOn (hD.mono (subset_closure.trans hWΩ))

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-! ### Products with maps of class `W^{1,d/2}_loc` -/

/-- **`G^{2,d/2}_loc ⊆ G^{1,d}_loc`** in dimension `d`, by the critical Sobolev embedding of the
derivative. -/
theorem MemWkpLoc.memWkpLoc_one_finrank (h : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) :
    G.MemWkpLoc 1 (finrank ℝ E) Ω O μ := by
  obtain ⟨D, hD, -⟩ := (h.memW1pLoc one_le_two).exists_hasWeakFDerivOn
  have hDd := (h.memW1pLoc_weakDeriv hD).memLpLoc_finrank
  exact memWkpLoc_one_iff.2 ⟨TauCeti.memW1pLoc_iff.2
    ⟨h.memLp_top.memLpLoc.mono_exponent le_top, D, hD, hDd⟩, h.ae_mem⟩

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
  TauCeti.MemW1pLoc.bilin_of_finrank L hd (h.memW1pLoc le_rfl) h.memLp_top.memLpLoc hB

/-- **The Leibniz rule for critical gauge transformations.** In dimension `d ≥ 3`, if
`O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,d/2}_loc(Ω)` have weak derivatives `D` and `DB`, then `L(O, B)`
has weak derivative `L(D, B) + L(O, DB)`. -/
theorem MemWkpLoc.hasWeakFDerivOn_bilin (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    (hd : 3 ≤ finrank ℝ E)
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _) {D DB}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hDB : TauCeti.HasWeakFDerivOn μ Ω B DB)
    (hB : TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω B μ) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x => L (O x) (B x)) fun x =>
      L.precompL E (D x) (B x) + L.precompR E (O x) (DB x) :=
  have := ENNReal.HolderTriple.div_two (finrank ℝ E)
  h.hasWeakFDerivOn_bilin_of_holderTriple (ENNReal.one_lt_natCast_div_two_iff.2 hd) L hD hDB hB
    hB.memLpLoc_finrank

end Bilin

/-- **Products in `G^{2,d/2}_loc`.** In dimension `d ≥ 3`, if `O₁, O₂ ∈ G^{2,d/2}_loc(Ω)`, then
`O₁ O₂ ∈ G^{2,d/2}_loc(Ω)`. -/
theorem MemWkpLoc.mul_of_finrank (h₁ : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O₁ μ)
    (h₂ : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O₂ μ) (hd : 3 ≤ finrank ℝ E) :
    G.MemWkpLoc 2 (finrank ℝ E / 2) Ω (O₁ * O₂) μ := by
  simpa only [Nat.cast_ofNat] using MemWkpLoc.mul_of_critical one_le_two hd
    (by simpa only [Nat.cast_ofNat] using h₁) (by simpa only [Nat.cast_ofNat] using h₂)

/-! ### The Maurer–Cartan form and the adjoint action -/

/-- **The Maurer–Cartan form is of class `W^{1,d/2}_loc`.** In dimension `d ≥ 3`, let
`O ∈ G^{2,d/2}_loc(Ω)` have weak derivative `D`. Then the one-form `v ↦ O;v = (D v) O⁻¹` is in
`W^{1,d/2}_loc(Ω)`. -/
theorem MemWkpLoc.memW1pLoc_rightMaurerCartan (h : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D x) (O x)⁻¹) μ :=
  TauCeti.memW1pLoc_iff_forall_memWkp_one.2 fun _ hW hWΩ => by
    simpa only [Nat.cast_ofNat, Nat.reduceSub] using
      MemWkpLoc.memWkp_rightMaurerCartan one_le_two hd
        (by simpa only [Nat.cast_ofNat] using h) hD hW hWΩ

/-- **The adjoint action preserves `W^{1,d/2}_loc`.** In dimension `d ≥ 3`, if
`O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,d/2}_loc(Ω; M_n(𝕜))`, then
`Ad(O) B = O B O⁻¹ ∈ W^{1,d/2}_loc(Ω; M_n(𝕜))`. -/
theorem MemWkpLoc.memW1pLoc_conj (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) {B : E → Matrix n n 𝕜}
    (hB : TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω B μ) :
    TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω (fun x => O x * B x * (O x)⁻¹) μ :=
  h.inv.memW1pLoc_bilin hd (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip
    (h.memW1pLoc_bilin hd (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hB)

/-- **The Leibniz rule for the adjoint action, almost everywhere.** In dimension `d ≥ 3`, let
`O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,d/2}_loc(Ω; M_n(𝕜))` have weak derivatives `D` and `DB`, and
let `D'` be a weak derivative of `Ad(O) B = O B O⁻¹`. Then
`∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere on `Ω`, where `O;v = (D v) O⁻¹`. This
is the Sobolev counterpart of `TauCeti.fderiv_mul_mul_ringInverse_apply`. -/
theorem MemWkpLoc.ae_weakDeriv_conj (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) {B : E → Matrix n n 𝕜} {D DB D'}
    (hB : TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω B μ) (hD : TauCeti.HasWeakFDerivOn μ Ω O D)
    (hDB : TauCeti.HasWeakFDerivOn μ Ω B DB)
    (hD' : TauCeti.HasWeakFDerivOn μ Ω (fun x => O x * B x * (O x)⁻¹) D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v = O x * DB x v * (O x)⁻¹ +
      (D x v * (O x)⁻¹ * (O x * B x * (O x)⁻¹) - O x * B x * (O x)⁻¹ * (D x v * (O x)⁻¹)) := by
  have := ENNReal.HolderTriple.div_two (finrank ℝ E)
  exact h.ae_weakDeriv_conj_of_holderTriple (ENNReal.one_lt_natCast_div_two_iff.2 hd) hB
    hB.memLpLoc_finrank hD hDB hD'

end ClosedSubgroup
