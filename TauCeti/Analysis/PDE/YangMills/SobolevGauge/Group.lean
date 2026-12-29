/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Bilinear
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Products and inverses of Sobolev maps into a closed subgroup of `U(n)`

Let `G` be a closed subgroup of the unitary group `U(n)`. Elements of the Sobolev classes
`G^{k,p}(Ω)` and `G^{k,p}_loc(Ω)` (`ClosedSubgroup.MemWkp`, `ClosedSubgroup.MemWkpLoc`) take values
in `G` only almost everywhere, and at the critical exponent they need not be continuous. This file
shows that the group operations of `G` act on them, and computes the weak derivatives of products
and inverses.

* Inversion `O ↦ O⁻¹` preserves `G^{k,p}` and `G^{k,p}_loc` for every `k` and `p`
  (`ClosedSubgroup.MemWkp.inv`, `ClosedSubgroup.MemWkpLoc.inv`). Almost everywhere `O⁻¹` is the
  conjugate transpose `Oᴴ`, and the conjugate transpose is a real-linear isometry of the matrices.
* For `p > 1` the pointwise product preserves `G^{1,p}` and `G^{1,p}_loc`
  (`ClosedSubgroup.MemWkp.mul`, `ClosedSubgroup.MemWkpLoc.mul`).
* For `p > 1`, the weak derivatives of products and inverses of elements of `G^{1,p}_loc`, and so
  of `G^{k,p}_loc` for every `k ≥ 1`, are given by the Leibniz rule `∂ᵥ(O₁O₂) = (∂ᵥO₁)O₂ + O₁∂ᵥO₂`
  (`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`) and by `∂ᵥ(O⁻¹) = -O⁻¹(∂ᵥO)O⁻¹`
  (`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_inv`).
* Consequently the right Maurer–Cartan forms `O;v = (∂ᵥO)O⁻¹`, formed with weak derivatives,
  satisfy almost everywhere the identities `(O₁O₂);v = O₁;v + Ad(O₁)(O₂;v)`
  (`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mul`) and `(O⁻¹);v = -Ad(O⁻¹)(O;v)`
  (`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_inv`), the Sobolev counterparts of
  `TauCeti.rightMaurerCartan_mul` and `TauCeti.rightMaurerCartan_ringInverse` for smooth maps.
* The adjoint action `Ad(O) B = O B O⁻¹` on Sobolev maps `B` satisfies
  `∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere
  (`ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj_of_holderTriple`). If `B` takes values in the Lie
  algebra of `G` almost everywhere, so does `Ad(O) B`
  (`ClosedSubgroup.ae_conj_mem_matrixLieAlgebra`).
* In dimension `d ≥ 2`, the Leibniz rules for bilinear products and for the adjoint action hold for
  all `O ∈ G^{1,d}_loc` and `B ∈ W^{1,p}_loc` with `p > 1`
  (`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_bilin`, `ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj`),
  since the Sobolev embedding gives the integrability of `B` that the products need.

The only property of the values used is that they are unitary, hence bounded, so that the
Leibniz rule for weak derivatives applies with a bounded factor
(`TauCeti.HasWeakFDerivOn.bilin_of_holderTriple`); that rule asks for derivatives in `Lᵖ` with
`p > 1`, which covers the critical exponents `p = d / k`, `1 ≤ k < d`. At order one the two
terms of the Leibniz rule are products of an `Lᵖ` derivative and a bounded factor, so the product
stays in `G^{1,p}`. At orders `k ≥ 2` the Leibniz rule produces products of intermediate
derivatives of both factors, and membership of the product in `G^{k,p}` at the critical exponent
`p = d / k` rests on the Sobolev embeddings of these derivatives; this file treats the product at
order one. For the critical exponent and every order `k < d` see
`TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical`.

## Main declarations

* `ClosedSubgroup.ae_mul_mem_image`, `ClosedSubgroup.star_ae_eq_inv`,
  `ClosedSubgroup.ae_conj_mem_matrixLieAlgebra`: products, inverses and the adjoint action of maps
  with values in `G` almost everywhere.
* `ClosedSubgroup.MemWkp.inv`, `ClosedSubgroup.MemWkpLoc.inv`: inverses.
* `ClosedSubgroup.MemWkp.mul`, `ClosedSubgroup.MemWkpLoc.mul`: products at order one.
* `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_bilin_of_holderTriple`: the Leibniz rule for bilinear
  products with Sobolev functions.
* `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`, `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_inv`:
  the weak derivatives of products and inverses.
* `ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mul`,
  `ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_inv`: the right Maurer–Cartan identities almost
  everywhere.
* `ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj_of_holderTriple`: the Leibniz rule for the adjoint
  action.
* `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_bilin`, `ClosedSubgroup.MemWkpLoc.ae_weakDeriv_conj`:
  these Leibniz rules for `O ∈ G^{1,d}_loc` and maps of class `W^{1,p}_loc`, `p > 1`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemmas 3.1, 3.3
  and 3.4).
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory Module Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {k : ℕ} {p : ℝ≥0∞} {Ω : Opens E}
  {O O₁ O₂ : E → Matrix n n 𝕜} {μ : Measure E}

/-! ### Values and inverses -/

variable (G) in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The product of two maps with values in `G` almost everywhere has values in `G` almost
everywhere. -/
theorem ae_mul_mem_image {ν : Measure E}
    (h₁ : ∀ᵐ x ∂ν, O₁ x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (h₂ : ∀ᵐ x ∂ν, O₂ x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ∀ᵐ x ∂ν, (O₁ * O₂) x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G := by
  filter_upwards [h₁, h₂] with x using mul_mem_image_coe_matrix

variable (G) in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The conjugate transpose of a map with values in `G` almost everywhere agrees almost everywhere
with its inverse. -/
theorem star_ae_eq_inv {ν : Measure E}
    (h : ∀ᵐ x ∂ν, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    (fun x => star (O x)) =ᵐ[ν] O⁻¹ :=
  h.mono fun _ ⟨g, _, hg⟩ => by
    simp only [Pi.inv_apply, ← hg, Matrix.UnitaryGroup.coe_nonsing_inv]

variable (G) in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The adjoint action of a map with values in `G` preserves functions with values in the Lie
algebra `𝔤` of `G`: if `O` has values in `G` and `B` has values in `𝔤` almost everywhere, then
`Ad(O) B = O B O⁻¹` has values in `𝔤` almost everywhere. For `O ∈ G^{k,p}_loc(Ω)` the first
hypothesis is `ClosedSubgroup.MemWkpLoc.ae_mem`. -/
theorem ae_conj_mem_matrixLieAlgebra {ν : Measure E} {B : E → Matrix n n 𝕜}
    (hO : ∀ᵐ x ∂ν, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (hB : ∀ᵐ x ∂ν, B x ∈ G.matrixLieAlgebra) :
    ∀ᵐ x ∂ν, O x * B x * (O x)⁻¹ ∈ G.matrixLieAlgebra := by
  filter_upwards [hO, hB] with x ⟨g, hg, hgx⟩ hx
  rw [← hgx, Matrix.UnitaryGroup.coe_nonsing_inv]
  exact G.mul_mul_star_mem_matrixLieAlgebra hg hx

section Inv

variable [OpensMeasurableSpace E]

/-- **Inverses in `G^{k,p}`.** If `O ∈ G^{k,p}(Ω)`, then `O⁻¹ ∈ G^{k,p}(Ω)`. -/
theorem MemWkp.inv (h : G.MemWkp k p Ω O μ) : G.MemWkp k p Ω O⁻¹ μ :=
  memWkp_iff.2 ⟨(h.memWkp.clm_comp
      (starL' ℝ : Matrix n n 𝕜 ≃L[ℝ] Matrix n n 𝕜).toContinuousLinearMap).congr_ae
      (G.star_ae_eq_inv h.ae_mem),
    h.ae_mem.mono fun _ => inv_mem_image_coe_matrix⟩

/-- **Inverses in `G^{k,p}_loc`.** If `O ∈ G^{k,p}_loc(Ω)`, then `O⁻¹ ∈ G^{k,p}_loc(Ω)`. -/
theorem MemWkpLoc.inv (h : G.MemWkpLoc k p Ω O μ) : G.MemWkpLoc k p Ω O⁻¹ μ :=
  memWkpLoc_iff.2 ⟨fun _ hW hWΩ => (h.memWkp_of_isCompact_closure hW hWΩ).inv.memWkp,
    h.ae_mem.mono fun _ => inv_mem_image_coe_matrix⟩

end Inv

/-! ### Weak derivatives of products and inverses -/

section WeakDeriv

-- The weak derivatives are bound without a type ascription, so that they get their type from
-- `TauCeti.HasWeakFDerivOn`: their codomain then carries the topology of the operator norm, as
-- `ContinuousLinearMap.precompL` and `ContinuousLinearMap.mulLeftRight` require. The plain
-- `E →L[ℝ] Matrix n n 𝕜` would elaborate with the product topology of the matrices, which is
-- equal to it but not reducibly so.
variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **The Leibniz rule for bilinear products with gauge transformations.** Let `1/s + 1/t = 1/r`
with `r > 1`. If `O ∈ G^{1,s}_loc(Ω)` and `B ∈ W^{1,r}_loc(Ω) ∩ Lᵗ_loc(Ω)` have weak derivatives `D`
and `DB`, then `L(O, B)` has weak derivative `L(D, B) + L(O, DB)` for every bilinear `L`. -/
theorem MemWkpLoc.hasWeakFDerivOn_bilin_of_holderTriple {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {B : E → F}
    {r s t : ℝ≥0∞} [ENNReal.HolderTriple s t r] (hr : 1 < r) (h : G.MemWkpLoc 1 s Ω O μ)
    -- The domain of `L` carries the topology of the norm, as above.
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _) {D DB}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hDB : TauCeti.HasWeakFDerivOn μ Ω B DB)
    (hB : TauCeti.MemW1pLoc r Ω B μ) (hBt : TauCeti.MemLpLoc t Ω B μ) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x => L (O x) (B x)) fun x =>
      L.precompL E (D x) (B x) + L.precompR E (O x) (DB x) :=
  hD.bilin_of_holderTriple L hr hDB
    (fun _ _ hKΩ => h.memLp_top.mono_measure (Measure.restrict_mono_set μ hKΩ))
    (fun _ hK hKΩ => TauCeti.memLpLoc_iff.1
      ((h.memW1pLoc le_rfl).memLpLoc_of_hasWeakFDerivOn hD) _ hKΩ hK)
    (fun _ hK hKΩ => TauCeti.memLpLoc_iff.1 hBt _ hKΩ hK)
    (fun _ hK hKΩ => TauCeti.memLpLoc_iff.1 (hB.memLpLoc_of_hasWeakFDerivOn hDB) _ hKΩ hK)

/-- **The Leibniz rule in `G^{1,p}_loc`.** For `p > 1`, if `O₁, O₂ ∈ G^{1,p}_loc(Ω)` have weak
derivatives `D₁` and `D₂`, then `O₁ O₂` has weak derivative `v ↦ (D₁ v) O₂ + O₁ (D₂ v)` on `Ω`.
This applies to `G^{k,p}_loc(Ω) ⊆ G^{1,p}_loc(Ω)` for every `k ≥ 1`. -/
theorem MemWkpLoc.hasWeakFDerivOn_mul (h₁ : G.MemWkpLoc 1 p Ω O₁ μ) (h₂ : G.MemWkpLoc 1 p Ω O₂ μ)
    (hp : 1 < p) {D₁ D₂} (hD₁ : TauCeti.HasWeakFDerivOn μ Ω O₁ D₁)
    (hD₂ : TauCeti.HasWeakFDerivOn μ Ω O₂ D₂) :
    TauCeti.HasWeakFDerivOn μ Ω (O₁ * O₂) fun x =>
      (mul ℝ (Matrix n n 𝕜)).precompL E (D₁ x) (O₂ x) +
        (mul ℝ (Matrix n n 𝕜)).precompR E (O₁ x) (D₂ x) := by
  simpa only [mul_apply', Pi.mul_def] using
    h₁.hasWeakFDerivOn_bilin_of_holderTriple (t := ∞) hp (mul ℝ (Matrix n n 𝕜)) hD₁ hD₂
      (h₂.memW1pLoc le_rfl) h₂.memLp_top.memLpLoc

/-- **The weak derivative of the inverse in `G^{1,p}_loc`.** For `p > 1`, if `O ∈ G^{1,p}_loc(Ω)`
has weak derivative `D`, then `O⁻¹` has weak derivative `v ↦ -O⁻¹ (D v) O⁻¹` on `Ω`. -/
theorem MemWkpLoc.hasWeakFDerivOn_inv (h : G.MemWkpLoc 1 p Ω O μ) (hp : 1 < p)
    {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    TauCeti.HasWeakFDerivOn μ Ω O⁻¹ fun x =>
      -(mulLeftRight ℝ (Matrix n n 𝕜) (O x)⁻¹ (O x)⁻¹ ∘L D x) := by
  -- Differentiating `O O⁻¹ = 1` determines a weak derivative `D'` of `O⁻¹` through `D`.
  obtain ⟨D', hD', -⟩ := (h.inv.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  have h1 : TauCeti.HasWeakFDerivOn μ Ω (O * O⁻¹) fun _ => 0 :=
    (TauCeti.hasWeakFDerivOn_const (1 : Matrix n n 𝕜)).congr_ae <| h.ae_mem.mono fun x hx =>
      (Matrix.mul_nonsing_inv _ (isUnit_det_of_mem_image_coe_matrix hx)).symm
  refine hD'.congr_ae_deriv ?_
  filter_upwards [(h.hasWeakFDerivOn_mul h.inv hp hD hD').ae_eq h1, h.ae_mem] with x hx hOx
  ext1 v
  have hv := congrArg (· v) hx
  simp only [Pi.inv_apply, add_apply, precompL_apply, precompR_apply, compL_apply, comp_apply,
    mul_apply', zero_apply] at hv
  -- From `(D v) O⁻¹ + O (D' v) = 0`, multiply on the left by `O⁻¹`.
  rw [← Matrix.one_mul (D' x v),
    ← Matrix.nonsing_inv_mul _ (isUnit_det_of_mem_image_coe_matrix hOx), Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_right hv]
  simp only [neg_apply, comp_apply, mulLeftRight_apply, Matrix.mul_neg, Matrix.mul_assoc]

/-- **The Maurer–Cartan form of a product, almost everywhere.** For `p > 1`, let
`O₁, O₂ ∈ G^{1,p}_loc(Ω)` have weak derivatives `D₁`, `D₂`, and let `D` be a weak derivative of
`O₁ O₂`. Then the right Maurer–Cartan forms satisfy `(O₁O₂);v = O₁;v + Ad(O₁)(O₂;v)` almost
everywhere on `Ω`, that is,
`(D v) (O₁ O₂)⁻¹ = (D₁ v) O₁⁻¹ + O₁ ((D₂ v) O₂⁻¹) O₁⁻¹`. -/
theorem MemWkpLoc.ae_rightMaurerCartan_mul (h₁ : G.MemWkpLoc 1 p Ω O₁ μ)
    (h₂ : G.MemWkpLoc 1 p Ω O₂ μ) (hp : 1 < p) {D₁ D₂ D}
    (hD₁ : TauCeti.HasWeakFDerivOn μ Ω O₁ D₁) (hD₂ : TauCeti.HasWeakFDerivOn μ Ω O₂ D₂)
    (hD : TauCeti.HasWeakFDerivOn μ Ω (O₁ * O₂) D) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D x v * (O₁ x * O₂ x)⁻¹ =
      D₁ x v * (O₁ x)⁻¹ + O₁ x * (D₂ x v * (O₂ x)⁻¹) * (O₁ x)⁻¹ := by
  filter_upwards [hD.ae_eq (h₁.hasWeakFDerivOn_mul h₂ hp hD₁ hD₂), h₂.ae_mem] with x hx hO₂ v
  rw [hx]
  simp only [add_apply, precompL_apply, precompR_apply, compL_apply, comp_apply, mul_apply',
    Matrix.mul_inv_rev, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_of_mem_image_coe_matrix hO₂)]

/-- **The Maurer–Cartan form of the inverse, almost everywhere.** For `p > 1`, let
`O ∈ G^{1,p}_loc(Ω)` have weak derivative `D`, and let `D'` be a weak derivative of `O⁻¹`. Then the
right Maurer–Cartan forms satisfy `(O⁻¹);v = -Ad(O⁻¹)(O;v)` almost everywhere on `Ω`, that is,
`(D' v) (O⁻¹)⁻¹ = -O⁻¹ ((D v) O⁻¹) O`. -/
theorem MemWkpLoc.ae_rightMaurerCartan_inv (h : G.MemWkpLoc 1 p Ω O μ) (hp : 1 < p)
    {D D'} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hD' : TauCeti.HasWeakFDerivOn μ Ω O⁻¹ D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v * ((O x)⁻¹)⁻¹ = -((O x)⁻¹ * (D x v * (O x)⁻¹) * O x) := by
  filter_upwards [hD'.ae_eq (h.hasWeakFDerivOn_inv hp hD), h.ae_mem] with x hx hOx v
  rw [hx, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_mem_image_coe_matrix hOx)]
  simp only [neg_apply, comp_apply, mulLeftRight_apply, Matrix.neg_mul, Matrix.mul_assoc]

/-- **The Leibniz rule for the adjoint action, almost everywhere.** Let `1/s + 1/t = 1/r` with
`r > 1`. Let `O ∈ G^{1,s}_loc(Ω)` and `B ∈ W^{1,r}_loc(Ω; M_n(𝕜)) ∩ Lᵗ_loc(Ω)` have weak derivatives
`D` and `DB`, and let `D'` be a weak derivative of `Ad(O) B = O B O⁻¹`. Then
`∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere on `Ω`, where `O;v = (D v) O⁻¹`. This
is the Sobolev counterpart of `TauCeti.fderiv_mul_mul_ringInverse_apply`. -/
theorem MemWkpLoc.ae_weakDeriv_conj_of_holderTriple {r s t : ℝ≥0∞} [ENNReal.HolderTriple s t r]
    (hr : 1 < r) (h : G.MemWkpLoc 1 s Ω O μ) {B : E → Matrix n n 𝕜} {D DB D'}
    (hB : TauCeti.MemW1pLoc r Ω B μ) (hBt : TauCeti.MemLpLoc t Ω B μ)
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hDB : TauCeti.HasWeakFDerivOn μ Ω B DB)
    (hD' : TauCeti.HasWeakFDerivOn μ Ω (fun x => O x * B x * (O x)⁻¹) D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v = O x * DB x v * (O x)⁻¹ +
      (D x v * (O x)⁻¹ * (O x * B x * (O x)⁻¹) -
        O x * B x * (O x)⁻¹ * (D x v * (O x)⁻¹)) := by
  have hs : 1 < s := hr.trans_le (ENNReal.HolderTriple.le s t r)
  have hOB := h.hasWeakFDerivOn_bilin_of_holderTriple hr (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜))
    hD hDB hB hBt
  have hOBt : TauCeti.MemLpLoc t Ω
      (fun x => ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (O x) (B x)) μ :=
    (h.memLp_top.memLpLoc.clm_comp (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜))).clm_apply hBt
  have key := h.inv.hasWeakFDerivOn_bilin_of_holderTriple hr
    (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (h.hasWeakFDerivOn_inv hs hD) hOB
    (TauCeti.MemW1pLoc.bilin_of_holderTriple (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)) hr hD
      h.memLp_top.memLpLoc ((h.memW1pLoc le_rfl).memLpLoc_of_hasWeakFDerivOn hD) hB hBt)
    hOBt
  filter_upwards [hD'.ae_eq key, h.ae_mem] with x hx hOx v
  have hinv (M : Matrix n n 𝕜) : (O x)⁻¹ * (O x * M) = M :=
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_of_mem_image_coe_matrix hOx)
  rw [hx]
  simp only [Pi.inv_apply, add_apply, precompL_apply, precompR_apply, compL_apply, comp_apply,
    flip_apply, mul_apply', neg_apply, mulLeftRight_apply, Matrix.mul_neg, Matrix.add_mul,
    Matrix.mul_assoc, hinv]
  abel

end WeakDeriv

/-! ### Leibniz rules for `G^{1,d}_loc` in dimension `d` -/

section Finrank

-- The Sobolev embedding of `W^{1,p}_loc` is stated for inner product spaces.
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {O : E → Matrix n n 𝕜} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **The Leibniz rule for products with gauge transformations of class `G^{1,d}_loc`.** In
dimension `d ≥ 2`, if `O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,p}_loc(Ω)`, `p > 1`, have weak derivatives
`D` and `DB`, then `L(O, B)` has weak derivative `L(D, B) + L(O, DB)` for every bilinear `L`. This
applies to `O ∈ G^{k,d/k}_loc(Ω)` for `1 ≤ k ≤ d`, by
`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`. -/
theorem MemWkpLoc.hasWeakFDerivOn_bilin {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {B : E → F}
    (hp : 1 < p) (hd : 2 ≤ finrank ℝ E) (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    -- The domain of `L` carries the topology of the norm, as above.
    (L : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (F →L[ℝ] H) _ _ _ _) {D DB}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hDB : TauCeti.HasWeakFDerivOn μ Ω B DB)
    (hB : TauCeti.MemW1pLoc p Ω B μ) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x => L (O x) (B x)) fun x =>
      L.precompL E (D x) (B x) + L.precompR E (O x) (DB x) := by
  obtain ⟨r, q, hr, hrp, _, hBq⟩ := hB.exists_holderTriple_memLpLoc hp hd
  exact h.hasWeakFDerivOn_bilin_of_holderTriple hr L hD hDB (hB.mono_exponent hrp) hBq

/-- **The Leibniz rule for the adjoint action of `G^{1,d}_loc`.** In dimension `d ≥ 2`, let `p > 1`,
let `O ∈ G^{1,d}_loc(Ω)` and `B ∈ W^{1,p}_loc(Ω; M_n(𝕜))` have weak derivatives `D` and `DB`, and
let `D'` be a weak derivative of `Ad(O) B = O B O⁻¹`. Then
`∂ᵥ(Ad(O) B) = Ad(O) ∂ᵥB + [O;v, Ad(O) B]` almost everywhere on `Ω`, where `O;v = (D v) O⁻¹`. This
applies to `O ∈ G^{k,d/k}_loc(Ω)` for `1 ≤ k ≤ d`, by
`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`. -/
theorem MemWkpLoc.ae_weakDeriv_conj {B : E → Matrix n n 𝕜} (hp : 1 < p)
    (hd : 2 ≤ finrank ℝ E) (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) {D DB D'}
    (hB : TauCeti.MemW1pLoc p Ω B μ) (hD : TauCeti.HasWeakFDerivOn μ Ω O D)
    (hDB : TauCeti.HasWeakFDerivOn μ Ω B DB)
    (hD' : TauCeti.HasWeakFDerivOn μ Ω (fun x => O x * B x * (O x)⁻¹) D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v = O x * DB x v * (O x)⁻¹ +
      (D x v * (O x)⁻¹ * (O x * B x * (O x)⁻¹) -
        O x * B x * (O x)⁻¹ * (D x v * (O x)⁻¹)) := by
  obtain ⟨r, q, hr, hrp, _, hBq⟩ := hB.exists_holderTriple_memLpLoc hp hd
  exact h.ae_weakDeriv_conj_of_holderTriple hr (hB.mono_exponent hrp) hBq hD hDB hD'

end Finrank

/-! ### Products at order one -/

section Mul

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **Products in `G^{1,p}`.** For `p > 1`, if `O₁, O₂ ∈ G^{1,p}(Ω)`, then
`O₁ O₂ ∈ G^{1,p}(Ω)`. -/
theorem MemWkp.mul (h₁ : G.MemWkp 1 p Ω O₁ μ) (h₂ : G.MemWkp 1 p Ω O₂ μ) (hp : 1 < p) :
    G.MemWkp 1 p Ω (O₁ * O₂) μ := by
  obtain ⟨D₁, hD₁p, hD₁⟩ := h₁.memWkp.exists_memLp_hasWeakFDerivOn (k := 0)
  obtain ⟨D₂, hD₂p, hD₂⟩ := h₂.memWkp.exists_memLp_hasWeakFDerivOn (k := 0)
  -- The product `O₁ * O₂` is the image of `(O₁, O₂)` under the bilinear map `mul ℝ _`.
  have hmul : (fun x => ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (O₁ x) (O₂ x)) = O₁ * O₂ :=
    funext fun x => by rw [mul_apply', Pi.mul_apply]
  -- Both terms of the Leibniz rule are products of an `Lᵖ` derivative and a bounded factor.
  refine memWkp_iff.2 ⟨(h₁.memWkpLoc.hasWeakFDerivOn_mul h₂.memWkpLoc hp hD₁ hD₂).memWkp_one
    (hmul ▸ (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).memLp_of_bilin p h₁.memWkp.memLp
      h₂.memLp_top)
    ((((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).memLp_of_bilin p hD₁p
      h₂.memLp_top).add
      (((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E).memLp_of_bilin p h₁.memLp_top
        hD₂p)),
    G.ae_mul_mem_image h₁.ae_mem h₂.ae_mem⟩

/-- **Products in `G^{1,p}_loc`.** For `p > 1`, if `O₁, O₂ ∈ G^{1,p}_loc(Ω)`, then
`O₁ O₂ ∈ G^{1,p}_loc(Ω)`. -/
theorem MemWkpLoc.mul (h₁ : G.MemWkpLoc 1 p Ω O₁ μ) (h₂ : G.MemWkpLoc 1 p Ω O₂ μ) (hp : 1 < p) :
    G.MemWkpLoc 1 p Ω (O₁ * O₂) μ :=
  memWkpLoc_iff.2 ⟨fun _ hW hWΩ => ((h₁.memWkp_of_isCompact_closure hW hWΩ).mul
      (h₂.memWkp_of_isCompact_closure hW hWΩ) hp).memWkp,
    G.ae_mul_mem_image h₁.ae_mem h₂.ae_mem⟩

end Mul

end ClosedSubgroup
