/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.OfSpectralFamily.Polarization
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Polarization
public import Mathlib.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The projection-valued measure of a spectral family

Let `E` be a spectral family on a complex Hilbert space (`TauCeti.SpectralFamily`), with polarized
measures `μ_(ψ,ξ)` and operators `P(B)`, `⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)`
(`TauCeti.SpectralFamily.polarizedComplexMeasure`, `TauCeti.SpectralFamily.proj`). This file
completes the inverse construction from `E` to a projection-valued measure.

Applying `E(s)` to the second vector restricts the polarized measure to `(-∞, s]`: both complex
measures take the value `⟪ψ, E(min t s) ξ⟫` on `(-∞, t]`
(`TauCeti.SpectralFamily.polarizedComplexMeasure_apply_right_eq_restrict_Iic`). So
`P(B) E(s) = P(B ∩ (-∞, s])`, and the Dynkin π-λ theorem on the half-lines extends this to
multiplicativity `P(B) P(C) = P(B ∩ C)` for all Borel sets
(`TauCeti.SpectralFamily.proj_mul_proj`): complements use finite additivity, and countable
disjoint unions the countable additivity of the polarized measures. Each `P(B)` is therefore an
orthogonal projection, and the `P(B)` form the **projection-valued measure** of `E`
(`TauCeti.SpectralFamily.toProjValMeasure`), with diagonal measures `μ_ξ`, `P((-∞, t]) = E(t)`
and `P((a, b]) = E(b) - E(a)`.

It is the only projection-valued measure on `ℝ` whose spectral family is `E`
(`TauCeti.SpectralFamily.eq_toProjValMeasure_iff`), so spectral families and projection-valued
measures on `ℝ` correspond (`TauCeti.ProjValMeasure.spectralFamilyEquiv`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, §3.1, equation (3.14) and the
  inverse construction on p. 89.
-/

public section

open Function MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

namespace SpectralFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : SpectralFamily H)

/-- Applying `E(s)` to the second vector restricts the polarized measure to `(-∞, s]`. -/
theorem polarizedComplexMeasure_apply_right_eq_restrict_Iic (ψ ξ : H) (s : ℝ) :
    E.polarizedComplexMeasure ψ (E s ξ) = (E.polarizedComplexMeasure ψ ξ).restrict (Iic s) := by
  refine VectorMeasure.ext_of_Iic (fun t ↦ ?_) ?_
  · rw [polarizedComplexMeasure_Iic, apply_apply,
      VectorMeasure.restrict_apply _ measurableSet_Iic measurableSet_Iic, Iic_inter_Iic,
      polarizedComplexMeasure_Iic]
  · rw [polarizedComplexMeasure_univ, VectorMeasure.restrict_apply_univ,
      polarizedComplexMeasure_Iic]

/-- `P(B) E(s) = P(B ∩ (-∞, s])`. -/
theorem proj_mul_eq_proj_inter_Iic {B : Set ℝ} (hB : MeasurableSet B) (s : ℝ) :
    E.proj B * E s = E.proj (B ∩ Iic s) :=
  (E.eq_proj_iff _ _).2 fun ψ ξ ↦ by
    rw [mul_apply_eq_comp, inner_proj, polarizedComplexMeasure_apply_right_eq_restrict_Iic,
      VectorMeasure.restrict_apply _ measurableSet_Iic hB]

/-- `P(Cᶜ) = 1 - P(C)`. -/
theorem proj_compl {C : Set ℝ} (hC : MeasurableSet C) :
    E.proj Cᶜ = ContinuousLinearMap.id ℂ H - E.proj C := by
  rw [eq_sub_iff_add_eq', ← E.proj_union hC hC.compl disjoint_compl_right, union_compl_self,
    proj_univ]

/-- **Multiplicativity**: `P(B) P(C) = P(B ∩ C)`. -/
theorem proj_mul_proj {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    E.proj B * E.proj C = E.proj (B ∩ C) := by
  induction C, hC using MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic with
  | empty => rw [inter_empty, proj_empty, mul_zero]
  | basic t ht =>
    obtain ⟨s, rfl⟩ := ht
    rw [proj_Iic, E.proj_mul_eq_proj_inter_Iic hB]
  | compl C hC ih =>
    rw [E.proj_compl hC, ← ContinuousLinearMap.one_def, mul_sub, mul_one, ih,
      sub_eq_iff_eq_add', ← E.proj_union (hB.inter hC) (hB.inter hC.compl)
        (disjoint_compl_right.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, union_compl_self, inter_univ]
  | iUnion f hfd hfm ih =>
    refine (E.eq_proj_iff _ _).2 fun ψ ξ ↦ ?_
    have hBf : ∀ i, MeasurableSet (B ∩ f i) := fun i ↦ hB.inter (hfm i)
    have hdis : Pairwise (Disjoint on fun i ↦ B ∩ f i) :=
      fun i j hij ↦ (hfd hij).mono inter_subset_right inter_subset_right
    have hsym (x y : H) : ⟪E.proj B x, y⟫_ℂ = ⟪x, E.proj B y⟫_ℂ := by
      simpa using (E.isSelfAdjoint_proj B).isSymmetric x y
    rw [mul_apply_eq_comp, ← hsym, inner_proj,
      VectorMeasure.of_disjoint_iUnion hfm hfd, inter_iUnion,
      VectorMeasure.of_disjoint_iUnion hBf hdis]
    refine tsum_congr fun i ↦ ?_
    rw [← E.inner_proj (f i), hsym, ← mul_apply_eq_comp, ih i, inner_proj]

/-- Each `P(B)` of a Borel set `B` is an orthogonal projection. -/
theorem isStarProjection_proj {B : Set ℝ} (hB : MeasurableSet B) :
    IsStarProjection (E.proj B) where
  isIdempotentElem := by
    rw [IsIdempotentElem, E.proj_mul_proj hB hB, inter_self]
  isSelfAdjoint := E.isSelfAdjoint_proj B

/-- The **projection-valued measure** of a spectral family `E`: the orthogonal projections `P(B)`
with `⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)`, whose diagonal measures are the Lebesgue–Stieltjes measures `μ_ξ`
of `E`. -/
noncomputable def toProjValMeasure : ProjValMeasure ℝ H where
  proj B _ := E.proj B
  diag := E.diag
  diag_finite := inferInstance
  inner_proj _ hB ξ := E.inner_proj_self hB ξ
  proj_univ := E.proj_univ
  proj_inter _ _ hB₁ hB₂ := E.proj_mul_proj hB₁ hB₂

/-- The projections of `E.toProjValMeasure` are the operators `P(B)`. -/
@[simp]
theorem toProjValMeasure_proj (B : Set ℝ) (hB : MeasurableSet B) :
    E.toProjValMeasure.proj B hB = E.proj B :=
  (rfl)

/-- The diagonal measures of `E.toProjValMeasure` are the Lebesgue–Stieltjes measures `μ_ξ`. -/
@[simp]
theorem toProjValMeasure_diag (ξ : H) : E.toProjValMeasure.diag ξ = E.diag ξ :=
  (rfl)

/-- The polarized measures of `E.toProjValMeasure` are the polarized measures `μ_(ψ,ξ)` of `E`. -/
@[simp]
theorem toProjValMeasure_polarizedComplexMeasure (ψ ξ : H) :
    E.toProjValMeasure.polarizedComplexMeasure ψ ξ = E.polarizedComplexMeasure ψ ξ := by
  ext B hB
  rw [ProjValMeasure.polarizedComplexMeasure_apply _ _ _ B hB, toProjValMeasure_proj, inner_proj]

/-- The projection-valued measure of `E` assigns `E(b) - E(a)` to `(a, b]`. -/
theorem toProjValMeasure_proj_Ioc {a b : ℝ} (hab : a ≤ b) :
    E.toProjValMeasure.proj (Ioc a b) measurableSet_Ioc = E b - E a :=
  E.proj_Ioc hab

/-- The spectral family of the projection-valued measure of `E` is `E`. -/
@[simp]
theorem spectralFamily_toProjValMeasure : E.toProjValMeasure.spectralFamily = E :=
  ext fun t ↦ by rw [ProjValMeasure.spectralFamily_apply, toProjValMeasure_proj, proj_Iic]

/-- **Uniqueness of the inverse construction.** A projection-valued measure on `ℝ` is the
projection-valued measure of `E` iff its spectral family is `E`, that is iff it assigns `E(t)` to
every half-line `(-∞, t]`. -/
theorem eq_toProjValMeasure_iff (P : ProjValMeasure ℝ H) :
    P = E.toProjValMeasure ↔ P.spectralFamily = E :=
  ⟨fun h ↦ h ▸ E.spectralFamily_toProjValMeasure, fun h ↦
    ProjValMeasure.ext_of_spectralFamily fun t ↦ by rw [h, spectralFamily_toProjValMeasure]⟩

end SpectralFamily

namespace ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The projection-valued measure of the spectral family of `P` is `P`. -/
@[simp]
theorem toProjValMeasure_spectralFamily (P : ProjValMeasure ℝ H) :
    P.spectralFamily.toProjValMeasure = P :=
  ((P.spectralFamily.eq_toProjValMeasure_iff P).2 rfl).symm

/-- **Spectral families and projection-valued measures on `ℝ` correspond**, by
`E(t) = P((-∞, t])` and the inverse construction. -/
noncomputable def spectralFamilyEquiv : ProjValMeasure ℝ H ≃ SpectralFamily H where
  toFun P := P.spectralFamily
  invFun E := E.toProjValMeasure
  left_inv := toProjValMeasure_spectralFamily
  right_inv := SpectralFamily.spectralFamily_toProjValMeasure

/-- `spectralFamilyEquiv` sends `P` to its spectral family. -/
@[simp]
theorem spectralFamilyEquiv_apply (P : ProjValMeasure ℝ H) :
    spectralFamilyEquiv P = P.spectralFamily :=
  (rfl)

/-- The inverse of `spectralFamilyEquiv` sends `E` to its projection-valued measure. -/
@[simp]
theorem spectralFamilyEquiv_symm_apply (E : SpectralFamily H) :
    spectralFamilyEquiv.symm E = E.toProjValMeasure :=
  (rfl)

end ProjValMeasure

end TauCeti
