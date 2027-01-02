/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
public import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Normed.Ring.IntUnits
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Scalar multiplicities of top-degree currents

An orientation identifies every integer-rectifiable
top-dimensional current with a signed integer multiplicity times ambient volume. A weight
locally integrable on the ambient open set defines a current by integrating the oriented
coefficient of each test form against that weight. A weight outside this class gives zero.
The indicator of a measurable set gives the set current.

## References

* Adapted from Riccardo Brasca's ColdingMinicozziTheory formalization,
  `ForTauCeti/Analysis/Distribution/Rectifiable/TopDegree.lean` at
  [`8e1333be`](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/8e1333be).
* H. Federer, *Geometric Measure Theory*, §§4.1.31 and 4.5.9.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, §12.1.
-/

public noncomputable section

open ContinuousAlternatingMap ContinuousLinearMap Distribution MeasureTheory Module Set
  TestFunction TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {n : ℕ∞} {m : ℕ} [Fact (finrank ℝ E = m)]
  (o : Orientation ℝ E (Fin m))

local notation "𝒞[" l "]" => 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ

private def topDegreeBasis : OrthonormalBasis (Fin m) ℝ E :=
  (stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out : finrank ℝ E = m))

/-- Integration of the oriented coefficient of a top-degree form against a scalar weight.
For a weight locally integrable on `Ω`, its integral interpretation is given by
`Orientation.weightedIntegrationCurrent_apply`. A weight that fails local integrability on
`Ω` gives the zero current. -/
def weightedIntegrationCurrent (u : E → ℝ) : 𝒞[m] :=
  let b := topDegreeBasis (E := E) (m := m)
  (o.signBasis b.toBasis : ℝ) • frameCurrent u (fun _ ↦ b)

/-- A top-degree weighted current can be computed in any orthonormal basis by multiplying
the frame current by the relative orientation sign. -/
theorem weightedIntegrationCurrent_eq_frameCurrent (u : E → ℝ)
    (b : OrthonormalBasis (Fin m) ℝ E) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u =
      (o.signBasis b.toBasis : ℝ) • frameCurrent u (fun _ ↦ b) := by
  let b₀ := topDegreeBasis (E := E) (m := m)
  have he : exteriorPower.ιMulti ℝ m b =
      b₀.toBasis.det b • exteriorPower.ιMulti ℝ m b₀ :=
    b₀.toBasis.exteriorPower_ιMulti_eq_det_smul b
  have hs : (o.signBasis b.toBasis : ℝ) * b₀.toBasis.det b = o.signBasis b₀.toBasis := by
    simpa only [OrthonormalBasis.coe_toBasis, ← Real.norm_eq_abs,
      b₀.det_to_matrix_orthonormalBasis b, div_one] using
        o.signBasis_mul_det_div_abs b₀.toBasis b.toBasis
  unfold weightedIntegrationCurrent
  rw [← frameCurrent_smul, ← frameCurrent_smul, frameCurrent_def, frameCurrent_def]
  congr 1
  funext x
  simp only [frameDensity_apply, Pi.smul_apply, smul_eq_mul, he, smul_smul]
  congr 1
  rw [mul_right_comm, hs]

/-- Failure of local integrability on the ambient open set gives the zero weighted current. -/
@[simp]
theorem weightedIntegrationCurrent_eq_zero_of_not_locallyIntegrableOn {u : E → ℝ}
    (hu : ¬ LocallyIntegrableOn u Ω volume) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u = 0 := by
  let b := topDegreeBasis (E := E) (m := m)
  have hb : exteriorPower.ιMulti ℝ m b ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).2 b.orthonormal.linearIndependent
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b, frameCurrent_def]
  suffices integralAgainstBilinCLM _ _ (frameDensity u (fun _ ↦ b)) = (0 : 𝒞[m]) by
    rw [this, smul_zero]
  refine integralAgainstBilinCLM_eq_zero fun h ↦ hu ?_
  rw [hμ] at h
  intro x hx
  obtain ⟨s, hs, hsi⟩ := h x hx
  have hsi' : IntegrableOn (fun y ↦ u y • exteriorPower.ιMulti ℝ m b) s volume :=
    hsi.congr (ae_of_all _ fun y ↦ frameDensity_apply u (fun _ ↦ b) y)
  exact ⟨s, hs, (integrable_smul_const (f := u) hb).1 hsi'⟩

/-- The zero weight gives the zero current. -/
@[simp]
theorem weightedIntegrationCurrent_zero :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) 0 = 0 := by
  simp [weightedIntegrationCurrent]

/-- Negating the weight negates the current, including its zero fallback. -/
@[simp]
theorem weightedIntegrationCurrent_neg (u : E → ℝ) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) (-u) = -o.weightedIntegrationCurrent u := by
  simp [weightedIntegrationCurrent]

/-- Scaling the weight scales the current, including its zero fallback. -/
@[simp]
theorem weightedIntegrationCurrent_smul (u : E → ℝ) (a : ℝ) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) (a • u) =
      a • o.weightedIntegrationCurrent u := by
  simp only [weightedIntegrationCurrent, frameCurrent_smul]
  exact smul_comm _ _ _

/-- Reversing the orientation negates the weighted current, including its zero fallback. -/
@[simp]
theorem weightedIntegrationCurrent_neg_orientation (u : E → ℝ) :
    (-o).weightedIntegrationCurrent (Ω := Ω) (n := n) u = -o.weightedIntegrationCurrent u := by
  let b := topDegreeBasis (E := E) (m := m)
  rw [(-o).weightedIntegrationCurrent_eq_frameCurrent u b,
    o.weightedIntegrationCurrent_eq_frameCurrent u b, Orientation.signBasis_neg]
  rw [Units.val_neg, Int.cast_neg]
  exact neg_smul (o.signBasis b.toBasis : ℝ) (frameCurrent u (fun _ ↦ b) : 𝒞[m])

/-- Almost everywhere equal weights on the ambient open set give the same current, including
when the weights fail to be locally integrable there. -/
theorem weightedIntegrationCurrent_congr_ae {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u = o.weightedIntegrationCurrent v := by
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b,
    o.weightedIntegrationCurrent_eq_frameCurrent v b]
  congr 1
  rw [frameCurrent_def, frameCurrent_def]
  apply integralAgainstBilinCLM_congr_ae
  rw [hμ]
  exact h.mono fun x hx ↦ by simp only [frameDensity_apply, hx]

/-- An integer weight defines an integer-rectifiable top current. This includes the weights that
are not locally integrable on the ambient open set, whose current is zero. -/
theorem isIntegerRectifiable_weightedIntegrationCurrent (u : E → ℤ) :
    IsIntegerRectifiable (o.weightedIntegrationCurrent (Ω := Ω) (n := n) (fun x ↦ (u x : ℝ))) := by
  by_cases hu : LocallyIntegrableOn (fun x ↦ (u x : ℝ)) Ω volume
  swap
  · rw [o.weightedIntegrationCurrent_eq_zero_of_not_locallyIntegrableOn hu]
    exact isIntegerRectifiable_zero
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  have hm := hu.aestronglyMeasurable.aemeasurable
  let w : E → ℤ := fun x ↦ ⌊hm.mk (fun y ↦ (u y : ℝ)) x⌋
  have heq : (fun x ↦ (u x : ℝ)) =ᵐ[volume.restrict Ω] (fun x ↦ (w x : ℝ)) :=
    hm.ae_eq_mk.mono fun x hx ↦ by
      simp only [w, ← hx, Int.floor_intCast]
  rw [o.weightedIntegrationCurrent_congr_ae heq]
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent _ b]
  have hw : IsIntegerRectifiable (frameCurrent (fun x ↦ (w x : ℝ)) (fun _ ↦ b) : 𝒞[m]) := by
    apply isIntegerRectifiable_frameCurrent_of_sub_mem_span b.orthonormal 0 hm.measurable_mk.floor
    · rw [hμ]
      exact hu.congr heq
    · intro x _
      rw [← OrthonormalBasis.coe_toBasis, Basis.span_eq]
      exact Submodule.mem_top
  simpa only [← Int.cast_smul_eq_zsmul ℝ] using hw.zsmul (o.signBasis b.toBasis : ℤ)

/-- The mass of a weighted top current with weight locally integrable on the ambient open set
is the integral of the absolute weight there. -/
@[simp]
theorem mass_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    mass (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) = ∫⁻ x in Ω, ‖u x‖ₑ ∂volume := by
  let b := topDegreeBasis (E := E) (m := m)
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b, FunLike.coe_smul, mass_smul,
    TauCeti.eNorm_intCast_units, one_mul, mass_frameCurrent (hμ ▸ hu) measurable_const
    (fun _ _ ↦ b.orthonormal), hμ]

/-- The weighted current integrates the coefficients in any orthonormal basis, with the
relative orientation sign. -/
theorem weightedIntegrationCurrent_apply_eq_signBasis_mul {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (b : OrthonormalBasis (Fin m) ℝ E)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.weightedIntegrationCurrent u ω = (o.signBasis b.toBasis : ℝ) * ∫ x, u x * ω x b ∂volume := by
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b, smul_apply, smul_eq_mul,
    frameCurrent_apply (hμ ▸ hu) measurable_const (fun _ _ ↦ b.orthonormal), hμ]

/-- A positively oriented orthonormal basis computes the weighted current by integration. -/
theorem weightedIntegrationCurrent_apply {u : E → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (b : OrthonormalBasis (Fin m) ℝ E) (hb : b.toBasis.orientation = o)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.weightedIntegrationCurrent u ω = ∫ x, u x * ω x b ∂volume := by
  subst o
  simp [Orientation.weightedIntegrationCurrent_apply_eq_signBasis_mul _ hu b ω]

/-- For a locally integrable weight on `Ω`, the local mass on an open set `U` is the integral
of its absolute value on `U ∩ Ω`. -/
@[simp]
theorem localMass_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {U : Set E} (hU : IsOpen U) :
    localMass (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) U =
      ∫⁻ x in U ∩ Ω, ‖u x‖ₑ ∂volume := by
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b, FunLike.coe_smul, localMass_smul,
    TauCeti.eNorm_intCast_units, one_mul, localMass_frameCurrent (hμ ▸ hu)
    measurable_const (fun _ _ ↦ OrthonormalBasis.orthonormal _) hU, hμ]

/-- The weighted current has locally finite mass. This includes the weights that are not
locally integrable on the ambient open set, whose current is zero. -/
theorem hasLocallyFiniteMass_weightedIntegrationCurrent (u : E → ℝ) :
    HasLocallyFiniteMass (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) := by
  by_cases hu : LocallyIntegrableOn u Ω volume
  swap
  · rw [o.weightedIntegrationCurrent_eq_zero_of_not_locallyIntegrableOn hu]
    exact hasLocallyFiniteMass_zero
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b]
  exact (hasLocallyFiniteMass_frameCurrent (hμ ▸ hu) (fun _ _ ↦ b.orthonormal)).smul _

/-- For a locally integrable weight on `Ω`, the mass measure of the weighted current is the
restriction to `Ω` of the volume with density the absolute weight. -/
@[simp]
theorem massMeasure_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    massMeasure (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) =
      (volume.withDensity fun x ↦ ‖u x‖ₑ).comap ((↑) : Ω → E) := by
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b, massMeasure_smul,
    TauCeti.eNorm_intCast_units, one_smul, massMeasure_frameCurrent (hμ ▸ hu)
    measurable_const (fun _ _ ↦ OrthonormalBasis.orthonormal _), hμ]

/-- Restricting a weighted current with locally integrable weight on `Ω` to a Borel set
multiplies the weight by the indicator of the set. -/
theorem massRestrict_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {A : Set E} (hA : MeasurableSet A) :
    massRestrict (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u)
        (hA.preimage measurable_subtypeVal) =
      o.weightedIntegrationCurrent (A.indicator u) := by
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b,
    o.weightedIntegrationCurrent_eq_frameCurrent (A.indicator u) b, massRestrict_smul]
  congr 1
  exact massRestrict_frameCurrent (hμ ▸ hu) measurable_const
    (fun _ _ ↦ OrthonormalBasis.orthonormal _) hA

/-- A constant weight gives the corresponding scalar multiple of the integration current. -/
@[simp]
theorem weightedIntegrationCurrent_const (c : ℝ) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) (fun _ ↦ c) = c • o.integrationCurrent Ω := by
  let b := topDegreeBasis (E := E) (m := m)
  ext ω : 1
  rw [o.weightedIntegrationCurrent_apply_eq_signBasis_mul
    ((locallyIntegrable_const c).locallyIntegrableOn _) b,
    smul_apply, smul_eq_mul, o.integrationCurrent_apply_eq_signBasis_mul Ω b.toBasis,
    b.addHaar_eq_volume, b.coe_toBasis, integral_const_mul]
  ring

/-- The unit weight gives the integration current of the ambient open set. -/
@[simp]
theorem weightedIntegrationCurrent_one :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) 1 = o.integrationCurrent Ω := by
  rw [Pi.one_def, o.weightedIntegrationCurrent_const, one_smul]

/-- The indicator weight gives the set current. -/
@[simp]
theorem weightedIntegrationCurrent_indicator_one {A : Set E} (hA : MeasurableSet A) :
    o.weightedIntegrationCurrent (n := n) (A.indicator 1) =
      massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) := by
  have h₁ : LocallyIntegrableOn (fun _ : E ↦ (1 : ℝ)) Ω volume :=
    (locallyIntegrable_const (μ := (volume : Measure E)) (1 : ℝ)).locallyIntegrableOn (Ω : Set E)
  have h := o.massRestrict_weightedIntegrationCurrent (Ω := Ω) (n := n) h₁ hA
  simpa only [Pi.one_def, o.weightedIntegrationCurrent_const, one_smul] using h.symm

/-- Scalar weighting is additive on locally integrable functions. -/
theorem weightedIntegrationCurrent_add {u v : E → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (hv : LocallyIntegrableOn v Ω volume) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) (u + v) = o.weightedIntegrationCurrent u +
      o.weightedIntegrationCurrent v := by
  let b := topDegreeBasis (E := E) (m := m)
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent (u + v) b,
    o.weightedIntegrationCurrent_eq_frameCurrent u b,
    o.weightedIntegrationCurrent_eq_frameCurrent v b, ← smul_add]
  congr 1
  exact frameCurrent_eq_add_of_ae (hμ ▸ hu.add hv) measurable_const
    (fun _ _ ↦ b.orthonormal) (hμ ▸ hu) measurable_const (fun _ _ ↦ b.orthonormal)
    (hμ ▸ hv) measurable_const (fun _ _ ↦ b.orthonormal)
    (ae_of_all _ fun x _ ω ↦ add_mul (u x) (v x) (ω (b : Fin m → E)))

/-- Scalar weighting preserves subtraction of locally integrable functions. -/
theorem weightedIntegrationCurrent_sub {u v : E → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (hv : LocallyIntegrableOn v Ω volume) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) (u - v) = o.weightedIntegrationCurrent u -
      o.weightedIntegrationCurrent v := by
  rw [sub_eq_add_neg, o.weightedIntegrationCurrent_add hu hv.neg,
    o.weightedIntegrationCurrent_neg, sub_eq_add_neg]

/-- Locally integrable weights give equal currents exactly when they agree almost everywhere
on the open domain. -/
theorem weightedIntegrationCurrent_inj {u v : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hv : LocallyIntegrableOn v Ω volume) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u = o.weightedIntegrationCurrent v ↔
      u =ᵐ[volume.restrict Ω] v := by
  refine ⟨fun h ↦ ?_, o.weightedIntegrationCurrent_congr_ae⟩
  have hz : mass (o.weightedIntegrationCurrent (Ω := Ω) (n := n) (u - v)) = 0 := by
    rw [o.weightedIntegrationCurrent_sub hu hv, h, sub_self]
    exact mass_zero
  rw [o.mass_weightedIntegrationCurrent (hu.sub hv)] at hz
  have hae := (lintegral_eq_zero_iff' (hu.sub hv).aestronglyMeasurable.aemeasurable.eNorm).1 hz
  exact hae.mono fun x hx ↦ sub_eq_zero.mp (eNorm_eq_zero.mp hx)

/-- Restricting a weighted current with locally integrable weight on the ambient open set to
tests on a smaller open set keeps its weight. -/
@[simp]
theorem weightedIntegrationCurrent_comp_monoCLM {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {W : Opens E} (hW : W ≤ Ω) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u ∘L
      (monoCLM ℝ : 𝓓^{n}(W, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] _) =
      o.weightedIntegrationCurrent (Ω := W) u := by
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b,
    o.weightedIntegrationCurrent_eq_frameCurrent u b, smul_comp]
  congr 1
  exact frameCurrent_comp_monoCLM hW (hμ ▸ hu) measurable_const
    (fun _ _ ↦ OrthonormalBasis.orthonormal _)

omit [Fact (finrank ℝ E = m)] in
/-- The restriction to a measurable set of the standard top-dimensional integration current
evaluates a test form by integrating its oriented coefficient over that set. -/
theorem massRestrict_integrationCurrent_apply {A : Set E} (hA : MeasurableSet A)
    (b : OrthonormalBasis (Fin m) ℝ E) (hb : b.toBasis.orientation = o)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ω =
      ∫ x in A, ω x b ∂volume := by
  have : Fact (finrank ℝ E = m) := ⟨by simpa using finrank_eq_card_basis b.toBasis⟩
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
  rw [← o.weightedIntegrationCurrent_indicator_one hA,
    o.weightedIntegrationCurrent_apply hAi b hb]
  simpa only [Pi.one_def, smul_eq_mul] using
    TauCeti.integral_indicator_one_smul (𝕜 := ℝ) (μ := volume) (f := fun x ↦ ω x b) hA

omit [Fact (finrank ℝ E = m)] in
/-- Restricting the set current to tests on a smaller open set gives the set current on
that open set. Both currents are zero if the degree is not the dimension of the space. -/
@[simp]
theorem massRestrict_integrationCurrent_comp_monoCLM {A : Set E} (hA : MeasurableSet A)
    {Ω' : Opens E} (h : Ω' ≤ Ω) :
    massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (monoCLM ℝ : 𝓓^{n}(Ω', E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) =
      massRestrict (o.integrationCurrent Ω') (hA.preimage measurable_subtypeVal) := by
  by_cases hm : finrank ℝ E = m
  swap
  · rw [o.integrationCurrent_eq_zero_of_finrank_ne Ω hm,
      o.integrationCurrent_eq_zero_of_finrank_ne Ω' hm]
    simp
  have : Fact (finrank ℝ E = m) := ⟨hm⟩
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
  rw [← o.weightedIntegrationCurrent_indicator_one hA,
    o.weightedIntegrationCurrent_comp_monoCLM hAi h,
    o.weightedIntegrationCurrent_indicator_one hA]

/-- A weight locally integrable on the ambient open set vanishes almost everywhere on the part of
`Ω` outside the distributional support of its current. -/
theorem ae_eq_zero_off_dsupport_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    ∀ᵐ x ∂volume.restrict Ω,
      x ∉ dsupport (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) → u x = 0 := by
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := topDegreeBasis (E := E) (m := m)
  rw [o.weightedIntegrationCurrent_eq_frameCurrent u b, ← frameCurrent_smul,
    ae_restrict_iff' Ω.isOpen.measurableSet]
  have h := ae_eq_zero_off_dsupport_frameCurrent (Ω := Ω) (n := n)
    (hμ ▸ hu.smul (o.signBasis b.toBasis : ℝ)) (τ := fun _ ↦ b) measurable_const
    (fun _ _ ↦ b.orthonormal)
  rw [hμ] at h
  have hε : (o.signBasis b.toBasis : ℝ) ≠ 0 := by simp
  filter_upwards [h] with x hx hxΩ hxs
  exact (smul_eq_zero.mp (hx hxΩ hxs)).resolve_left hε

/-- Every top-dimensional integer-rectifiable current has a signed
integer multiplicity in the fixed orientation, vanishing almost everywhere on the part of `Ω`
outside its distributional support. -/
theorem exists_integer_weightedIntegrationCurrent_eq_of_isIntegerRectifiable
    {Q : 𝒞[m]} (hQ : IsIntegerRectifiable Q) :
    ∃ m : E → ℤ, Measurable m ∧ LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω volume ∧
      Q = o.weightedIntegrationCurrent (fun x ↦ (m x : ℝ)) ∧
      ∀ᵐ x ∂volume.restrict Ω, x ∉ dsupport Q → m x = 0 := by
  obtain ⟨θ, τ, hθm, hτ, _, hθ, hτo, _, hQeq⟩ := isIntegerRectifiable_iff.mp hQ
  let b := topDegreeBasis (E := E) (m := m)
  have hspan (x : E) (j : Fin m) : τ x j ∈ Submodule.span ℝ (range b) := by
    simpa [b.coe_toBasis] using b.toBasis.mem_span (τ x j)
  let w (x : E) : ℤ := TauCeti.frameSign b (τ x) * θ x
  have hs : Measurable fun x ↦ TauCeti.frameSign b (τ x) := measurable_const.frameSign hτ
  have hw : LocallyIntegrableOn (fun x ↦ (w x : ℝ)) Ω μHE[m] := by
    simp only [w, Int.cast_mul]
    exact hθ.bdd_mul_of_ne_zero (C := 1) (measurable_from_top.comp hs).aestronglyMeasurable
      (ae_of_all _ fun x _ ↦ (Real.norm_eq_abs _).trans_le (by exact_mod_cast
        (TauCeti.abs_frameSign b (τ x)).le))
  have hQw : Q = frameCurrent (fun x ↦ (w x : ℝ)) (fun _ ↦ b) := by
    rw [hQeq]
    refine frameCurrent_eq_of_ae hθ hτ (fun x hx ↦ hτo x (by exact_mod_cast hx))
      hw measurable_const (fun _ _ ↦ b.orthonormal) ?_
    refine ae_of_all _ fun x _ φ ↦ ?_
    by_cases hx : θ x = 0
    · simp [w, hx]
    · have hφ : φ (τ x) = TauCeti.frameSign b (τ x) • φ b :=
        φ.toAlternatingMap.map_eq_frameSign_smul_of_mem_span b.orthonormal (hτo x hx) (hspan x)
      rw [hφ]
      simp only [w, Int.cast_mul, zsmul_eq_mul]
      ring
  let ε : ℤ := o.signBasis b.toBasis
  let v (x : E) : ℤ := ε * w x
  have hμ := (Fact.out : finrank ℝ E = m) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  have hv : LocallyIntegrableOn (fun x ↦ (v x : ℝ)) Ω volume := by
    simpa only [v, Int.cast_mul, Pi.smul_apply, smul_eq_mul] using (hμ ▸ hw).smul (ε : ℝ)
  have hQv : Q = o.weightedIntegrationCurrent (fun x ↦ (v x : ℝ)) := by
    rw [hQw, o.weightedIntegrationCurrent_eq_frameCurrent _ b]
    have hvw : (fun x ↦ (v x : ℝ)) = (ε : ℝ) • (fun x ↦ (w x : ℝ)) := by
      funext x
      simp only [v, Int.cast_mul, Pi.smul_apply, smul_eq_mul]
    rw [hvw, frameCurrent_smul, smul_smul]
    dsimp only [ε]
    rw [o.signBasis_cast_mul_self, one_smul]
  refine ⟨v, measurable_const.mul (hs.mul hθm), hv, hQv, ?_⟩
  rw [hQv]
  exact (o.ae_eq_zero_off_dsupport_weightedIntegrationCurrent hv).mono fun x hx hxs ↦
    Int.cast_eq_zero.mp (hx hxs)

end Orientation
