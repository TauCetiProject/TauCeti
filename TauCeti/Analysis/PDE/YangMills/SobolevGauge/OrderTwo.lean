/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Group
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.GraphStep.Local
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Bilinear
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Dilation
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic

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

The product and adjoint-action statements for a factor of class `W^{1,d/2}_loc` need only
`O ∈ G^{1,d}_loc(Ω)`, and are stated in that generality. The Maurer–Cartan form takes values in `𝔤`
almost everywhere (`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mem_matrixLieAlgebra`).

## Main results

* `ClosedSubgroup.memWkpLoc_two_iff`: `G^{2,p}_loc` consists of the elements of `G^{1,p}_loc` with
  derivative in `W^{1,p}_loc`.
* `ClosedSubgroup.MemWkpLoc.comp_add_right`, `ClosedSubgroup.MemWkpLoc.comp_smul`: translations and
  dilations act on `G^{2,p}_loc`.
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

/-- A map `O` with weak derivative `D` on `Ω` lies in `G^{2,p}_loc(Ω)` exactly when `O` lies in
`G^{1,p}_loc(Ω)` and `D` is of class `W^{1,p}_loc(Ω)`. -/
theorem memWkpLoc_two_iff {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    G.MemWkpLoc 2 p Ω O μ ↔ G.MemWkpLoc 1 p Ω O μ ∧ TauCeti.MemW1pLoc p Ω D μ := by
  refine ⟨fun h => ⟨h.of_le one_le_two, h.memW1pLoc_weakDeriv hD⟩, fun ⟨h, hD₁⟩ =>
    memWkpLoc_iff.2 ⟨fun W hW hWΩ => ?_, h.ae_mem⟩⟩
  exact (hD.mono (subset_closure.trans hWΩ)).memWkp_succ (k := 1) (h.memWkp hW hWΩ).memLp
    (hD₁.memWkp_one hW hWΩ)

section ChangeOfVariables

variable [μ.IsAddHaarMeasure] {Ω' : Opens E}

/-- **Translations in `G^{2,p}_loc`.** If `O ∈ G^{2,p}_loc(Ω)`, then `x ↦ O (x + b)` lies in
`G^{2,p}_loc` on every open set mapped into `Ω` by `x ↦ x + b`. -/
theorem MemWkpLoc.comp_add_right (h : G.MemWkpLoc 2 p Ω O μ) {b : E}
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) : G.MemWkpLoc 2 p Ω' (fun x => O (x + b)) μ := by
  obtain ⟨D, hD, -⟩ := (h.memW1pLoc one_le_two).exists_hasWeakFDerivOn
  exact (memWkpLoc_two_iff (hD.comp_add_right hΩ)).2 ⟨memWkpLoc_one_iff.2
    ⟨(h.memW1pLoc one_le_two).comp_add_right hΩ,
      ((quasiMeasurePreserving_add_right μ b).restrict hΩ).ae h.ae_mem⟩,
    (h.memW1pLoc_weakDeriv hD).comp_add_right hΩ⟩

/-- **Dilations in `G^{2,p}_loc`.** If `O ∈ G^{2,p}_loc(Ω)` and `c ≠ 0`, then `x ↦ O (c x)` lies in
`G^{2,p}_loc` on every open set mapped into `Ω` by `x ↦ c x`. -/
theorem MemWkpLoc.comp_smul (h : G.MemWkpLoc 2 p Ω O μ) {c : ℝ} (hc : c ≠ 0)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) : G.MemWkpLoc 2 p Ω' (fun x => O (c • x)) μ := by
  obtain ⟨D, hD, -⟩ := (h.memW1pLoc one_le_two).exists_hasWeakFDerivOn
  exact (memWkpLoc_two_iff (hD.comp_smul hc hΩ)).2 ⟨memWkpLoc_one_iff.2
    ⟨(h.memW1pLoc one_le_two).comp_smul hc hΩ,
      ((Measure.quasiMeasurePreserving_smul μ hc).restrict hΩ).ae h.ae_mem⟩,
    ((h.memW1pLoc_weakDeriv hD).comp_smul hc hΩ).const_smul c⟩

end ChangeOfVariables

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
  hD.bilin_of_finrank L hd hDB (h.memW1pLoc le_rfl) h.memLp_top.memLpLoc hB

end Bilin

/-- **Products in `G^{2,d/2}_loc`.** In dimension `d ≥ 3`, if `O₁, O₂ ∈ G^{2,d/2}_loc(Ω)`, then
`O₁ O₂ ∈ G^{2,d/2}_loc(Ω)`. -/
theorem MemWkpLoc.mul_of_finrank (h₁ : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O₁ μ)
    (h₂ : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O₂ μ) (hd : 3 ≤ finrank ℝ E) :
    G.MemWkpLoc 2 (finrank ℝ E / 2) Ω (O₁ * O₂) μ := by
  have h₁' := h₁.memWkpLoc_one_finrank
  have h₂' := h₂.memWkpLoc_one_finrank
  have hd1 : (1 : ℝ≥0∞) < finrank ℝ E := by exact_mod_cast (by omega : 1 < finrank ℝ E)
  obtain ⟨D₁, hD₁, -⟩ := (h₁'.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  obtain ⟨D₂, hD₂, -⟩ := (h₂'.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  have hmul := h₁'.mul h₂' hd1
  -- The derivative `(D₁ ·) O₂ + O₁ (D₂ ·)` is in `W^{1,d/2}_loc`.
  have hD := (h₂'.memW1pLoc_bilin hd ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip
    (h₁.memW1pLoc_weakDeriv hD₁)).add (h₁'.memW1pLoc_bilin hd
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E) (h₂.memW1pLoc_weakDeriv hD₂))
  refine memWkpLoc_iff.2 ⟨fun W hW hWΩ => ?_, hmul.ae_mem⟩
  exact ((h₁'.hasWeakFDerivOn_mul h₂' hd1 hD₁ hD₂).mono
    (subset_closure.trans hWΩ)).memWkp_succ (k := 1)
    (((hmul.memW1pLoc le_rfl).mono_exponent ENNReal.half_le_self).memWkp_one hW hWΩ).memLp
    (hD.memWkp_one hW hWΩ)

/-! ### The Maurer–Cartan form and the adjoint action -/

/-- **The Maurer–Cartan form is of class `W^{1,d/2}_loc`.** In dimension `d ≥ 3`, let
`O ∈ G^{2,d/2}_loc(Ω)` have weak derivative `D`. Then the one-form `v ↦ O;v = (D v) O⁻¹` is in
`W^{1,d/2}_loc(Ω)`. -/
theorem MemWkpLoc.memW1pLoc_rightMaurerCartan (h : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    TauCeti.MemW1pLoc (finrank ℝ E / 2) Ω
      (fun x => (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E (D x) (O x)⁻¹) μ :=
  h.memWkpLoc_one_finrank.inv.memW1pLoc_bilin hd
    ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).flip (h.memW1pLoc_weakDeriv hD)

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
  have hd1 : (1 : ℝ≥0∞) < finrank ℝ E := by exact_mod_cast (by omega : 1 < finrank ℝ E)
  have hOB := h.hasWeakFDerivOn_bilin hd (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hD hDB hB
  have key := h.inv.hasWeakFDerivOn_bilin hd (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip
    (h.hasWeakFDerivOn_inv hd1 hD) hOB
    (h.memW1pLoc_bilin hd (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hB)
  filter_upwards [hD'.ae_eq key, h.ae_mem] with x hx hOx v
  have hinv (M : Matrix n n 𝕜) : (O x)⁻¹ * (O x * M) = M :=
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_of_mem_image_coe_matrix hOx)
  rw [hx]
  simp only [Pi.inv_apply, add_apply, precompL_apply, precompR_apply, compL_apply, comp_apply,
    flip_apply, mul_apply', neg_apply, mulLeftRight_apply, Matrix.mul_neg, Matrix.add_mul,
    Matrix.mul_assoc, hinv]
  abel

end ClosedSubgroup
