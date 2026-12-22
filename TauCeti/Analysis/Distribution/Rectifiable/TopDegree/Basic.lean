/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Distribution.TestFunction.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Scalar multiplicities of top-degree currents

In positive ambient dimension, an orientation identifies every integer-rectifiable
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
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {n : ℕ∞} {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1)))

local notation "𝒞[" l "]" => 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- Integration of the oriented coefficient of a top-degree form against a scalar weight in
positive ambient dimension. For a weight locally integrable on `Ω`, its integral interpretation
is given by `Orientation.weightedIntegrationCurrent_apply`. It inherits the zero fallback of
`Distribution.frameCurrent` when the associated frame density is not locally integrable on `Ω`. -/
def weightedIntegrationCurrent (u : E → ℝ) : 𝒞[k + 1] :=
  frameCurrent u (fun _ ↦ o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1))

/-- The weighted current is the frame current in the oriented orthonormal basis. -/
theorem weightedIntegrationCurrent_eq_frameCurrent (u : E → ℝ) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u =
      frameCurrent u
        (fun _ ↦ o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)) :=
  (rfl)

/-- Failure of local integrability on the ambient open set gives the zero weighted current. -/
@[simp]
theorem weightedIntegrationCurrent_eq_zero_of_not_locallyIntegrableOn {u : E → ℝ}
    (hu : ¬ LocallyIntegrableOn u Ω volume) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u = 0 := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : exteriorPower.ιMulti ℝ (k + 1) b ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).2 b.orthonormal.linearIndependent
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, frameCurrent_def]
  refine integralAgainstBilinCLM_eq_zero fun h ↦ hu ?_
  rw [hμ] at h
  intro x hx
  obtain ⟨s, hs, hsi⟩ := h x hx
  have hsi' : IntegrableOn (fun y ↦ u y • exteriorPower.ιMulti ℝ (k + 1) b) s volume :=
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
  simp [weightedIntegrationCurrent]

/-- Reversing the orientation negates the weighted current, including its zero fallback. -/
@[simp]
theorem weightedIntegrationCurrent_neg_orientation (u : E → ℝ) :
    (-o).weightedIntegrationCurrent (Ω := Ω) (n := n) u = -o.weightedIntegrationCurrent u := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  let b' := (-o).finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hd : b.toBasis.det b' = -1 :=
    b.det_to_matrix_orthonormalBasis_of_opposite_orientation b' (by
      rw [o.finOrthonormalBasis_orientation, (-o).finOrthonormalBasis_orientation]
      exact Module.Ray.ne_neg_self o)
  have hw : exteriorPower.ιMulti ℝ (k + 1) b' = -exteriorPower.ιMulti ℝ (k + 1) b := by
    simpa [hd] using b.toBasis.exteriorPower_ιMulti_eq_det_smul b'
  have hD : frameDensity u (fun _ ↦ b') = frameDensity (-u) (fun _ ↦ b) := by
    funext x
    simp [frameDensity_apply, hw]
  rw [← o.weightedIntegrationCurrent_neg, weightedIntegrationCurrent,
    weightedIntegrationCurrent, frameCurrent_def, frameCurrent_def, hD]

/-- Almost everywhere equal weights on the ambient open set give the same current, including
when the weights fail to be locally integrable there. -/
theorem weightedIntegrationCurrent_congr_ae {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) u = o.weightedIntegrationCurrent v := by
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, o.weightedIntegrationCurrent_eq_frameCurrent,
    frameCurrent_def, frameCurrent_def]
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
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  have hm := hu.aestronglyMeasurable.aemeasurable
  let m : E → ℤ := fun x ↦ ⌊hm.mk (fun y ↦ (u y : ℝ)) x⌋
  have heq : (fun x ↦ (u x : ℝ)) =ᵐ[volume.restrict Ω] (fun x ↦ (m x : ℝ)) :=
    hm.ae_eq_mk.mono fun x hx ↦ by
      simp only [m, ← hx, Int.floor_intCast]
  rw [o.weightedIntegrationCurrent_congr_ae heq]
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  apply isIntegerRectifiable_frameCurrent_of_sub_mem_span b.orthonormal 0 hm.measurable_mk.floor
  · rw [hμ]
    exact hu.congr heq
  · intro x _
    rw [← OrthonormalBasis.coe_toBasis, Basis.span_eq]
    exact Submodule.mem_top

/-- The mass of a weighted top current with weight locally integrable on the ambient open set
is the integral of the absolute weight there. -/
theorem mass_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    mass (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) = ∫⁻ x in Ω, ‖u x‖ₑ ∂volume := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, mass_frameCurrent (hμ ▸ hu) measurable_const
    (fun _ _ ↦ b.orthonormal), hμ]

/-- For a weight locally integrable on the ambient open set, the weighted current integrates
the coefficient in any orthonormal basis of the orientation. -/
theorem weightedIntegrationCurrent_apply {u : E → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ E) (hb : b.toBasis.orientation = o)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    o.weightedIntegrationCurrent u ω = ∫ x, u x * ω x b ∂volume := by
  let b₀ := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hd : b.toBasis.det b₀ = 1 :=
    b.det_to_matrix_orthonormalBasis_of_same_orientation b₀
      (hb.trans (o.finOrthonormalBasis_orientation _ _).symm)
  have hw : exteriorPower.ιMulti ℝ (k + 1) b₀ = exteriorPower.ιMulti ℝ (k + 1) b := by
    simpa [hd] using b.toBasis.exteriorPower_ιMulti_eq_det_smul b₀
  have hD : frameDensity u (fun _ ↦ b₀) = frameDensity u (fun _ ↦ b) := by
    funext x
    simp [frameDensity_apply, hw]
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, frameCurrent_def, hD, ← frameCurrent_def,
    frameCurrent_apply (hμ ▸ hu) measurable_const (fun _ _ ↦ b.orthonormal), hμ]

/-- For a locally integrable weight on `Ω`, the local mass on an open set `U` is the integral
of its absolute value on `U ∩ Ω`. -/
theorem localMass_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {U : Set E} (hU : IsOpen U) :
    localMass (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) U =
      ∫⁻ x in U ∩ Ω, ‖u x‖ₑ ∂volume := by
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, localMass_frameCurrent (hμ ▸ hu)
    measurable_const (fun _ _ ↦ OrthonormalBasis.orthonormal _) hU, hμ]

/-- The weighted current has locally finite mass. This includes the weights that are not
locally integrable on the ambient open set, whose current is zero. -/
theorem hasLocallyFiniteMass_weightedIntegrationCurrent (u : E → ℝ) :
    HasLocallyFiniteMass (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) := by
  by_cases hu : LocallyIntegrableOn u Ω volume
  swap
  · rw [o.weightedIntegrationCurrent_eq_zero_of_not_locallyIntegrableOn hu]
    exact hasLocallyFiniteMass_zero
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent]
  exact hasLocallyFiniteMass_frameCurrent (hμ ▸ hu) (fun _ _ ↦ OrthonormalBasis.orthonormal _)

/-- For a locally integrable weight on `Ω`, the mass measure of the weighted current is the
restriction to `Ω` of the volume with density the absolute weight. -/
theorem massMeasure_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    massMeasure (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u) =
      (volume.withDensity fun x ↦ ‖u x‖ₑ).comap ((↑) : Ω → E) := by
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, massMeasure_frameCurrent (hμ ▸ hu)
    measurable_const (fun _ _ ↦ OrthonormalBasis.orthonormal _), hμ]

/-- Restricting a weighted current with locally integrable weight on `Ω` to a Borel set
multiplies the weight by the indicator of the set. -/
theorem massRestrict_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {A : Set E} (hA : MeasurableSet A) :
    massRestrict (o.weightedIntegrationCurrent (Ω := Ω) (n := n) u)
        (hA.preimage measurable_subtypeVal) =
      o.weightedIntegrationCurrent (A.indicator u) := by
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, o.weightedIntegrationCurrent_eq_frameCurrent]
  exact massRestrict_frameCurrent (hμ ▸ hu) measurable_const
    (fun _ _ ↦ OrthonormalBasis.orthonormal _) hA

/-- A constant weight gives the corresponding scalar multiple of the integration current. -/
@[simp]
theorem weightedIntegrationCurrent_const (c : ℝ) :
    o.weightedIntegrationCurrent (Ω := Ω) (n := n) (fun _ ↦ c) = c • o.integrationCurrent Ω := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  ext ω : 1
  rw [o.weightedIntegrationCurrent_apply ((locallyIntegrable_const c).locallyIntegrableOn _) b hb,
    smul_apply, smul_eq_mul, o.integrationCurrent_apply_eq_integral_volume b hb,
    integral_const_mul]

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
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent,
    o.weightedIntegrationCurrent_eq_frameCurrent, o.weightedIntegrationCurrent_eq_frameCurrent]
  exact frameCurrent_eq_add_of_ae (hμ ▸ hu.add hv) measurable_const
    (fun _ _ ↦ b.orthonormal) (hμ ▸ hu) measurable_const (fun _ _ ↦ b.orthonormal)
    (hμ ▸ hv) measurable_const (fun _ _ ↦ b.orthonormal)
    (ae_of_all _ fun x _ ω ↦ add_mul (u x) (v x) (ω (b : Fin (k + 1) → E)))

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
      (monoCLM ℝ : 𝓓^{n}(W, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) =
      o.weightedIntegrationCurrent (Ω := W) u := by
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [o.weightedIntegrationCurrent_eq_frameCurrent, o.weightedIntegrationCurrent_eq_frameCurrent]
  exact frameCurrent_comp_monoCLM hW (hμ ▸ hu) measurable_const
    (fun _ _ ↦ OrthonormalBasis.orthonormal _)

/-- In positive ambient dimension, every top-dimensional integer-rectifiable current has a signed
integer multiplicity in the fixed orientation, vanishing almost everywhere on the part of `Ω`
outside its distributional support. -/
theorem exists_integer_weightedIntegrationCurrent_eq_of_isIntegerRectifiable
    {Q : 𝒞[k + 1]} (hQ : IsIntegerRectifiable Q) :
    ∃ m : E → ℤ, Measurable m ∧ LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω volume ∧
      Q = o.weightedIntegrationCurrent (fun x ↦ (m x : ℝ)) ∧
      ∀ᵐ x ∂volume.restrict Ω, x ∉ dsupport Q → m x = 0 := by
  obtain ⟨θ, τ, hθm, hτ, _, hθ, hτo, _, hQeq⟩ := isIntegerRectifiable_iff.mp hQ
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hspan (x : E) (j : Fin (k + 1)) : τ x j ∈ Submodule.span ℝ (range b) := by
    simpa [b.coe_toBasis] using b.toBasis.mem_span (τ x j)
  let d : E → ℝ := fun x ↦ (Matrix.of fun j i ↦ ⟪b i, τ x j⟫_ℝ).det
  have hd : Measurable d := by dsimp only [d]; fun_prop
  have hsign (x : E) (hx : θ x ≠ 0) : d x = 1 ∨ d x = -1 :=
    Orthonormal.det_inner_eq_one_or_eq_neg_one b.orthonormal (hτo x hx) (hspan x)
  let m (x : E) : ℤ := if d x = 1 then θ x else -θ x
  have hm : Measurable m := hθm.piecewise (hd (measurableSet_singleton 1)) hθm.neg
  have heq : (fun x ↦ (m x : ℝ)) = fun x ↦ d x * θ x := by
    funext x
    by_cases hx : θ x = 0
    · simp [m, hx]
    · rcases hsign x hx with h | h
      · simp [m, h]
      · simp [m, h]
        norm_num
  have hdm : LocallyIntegrableOn (fun x ↦ d x * θ x) Ω μHE[k + 1] :=
    hθ.bdd_mul_of_ne_zero (C := 1) hd.aestronglyMeasurable
      (ae_of_all _ fun x hx ↦ by
        rcases hsign x (by exact_mod_cast hx) with h | h <;> simp [h])
  have hμ := (Fact.out : finrank ℝ E = k + 1) ▸
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  have hmi : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω volume := by
    rw [heq, ← hμ]
    exact hdm
  have hQm : Q = o.weightedIntegrationCurrent (fun x ↦ (m x : ℝ)) := by
    rw [hQeq, o.weightedIntegrationCurrent_eq_frameCurrent, heq]
    exact frameCurrent_eq_det_inner_mul hθ measurable_const (fun _ _ ↦ b.orthonormal)
      hτ (fun x hx ↦ hτo x (by exact_mod_cast hx)) (fun x _ ↦ hspan x)
  refine ⟨m, hm, hmi, hQm, (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_⟩
  have hzero := ae_eq_zero_off_dsupport_frameCurrent (Ω := Ω) (n := n)
    (hμ ▸ hmi) (τ := fun _ ↦ b) measurable_const (fun _ _ ↦ b.orthonormal)
  rw [hμ] at hzero
  rw [hQm, o.weightedIntegrationCurrent_eq_frameCurrent]
  filter_upwards [hzero] with x hx hxΩ hxs
  exact_mod_cast hx hxΩ hxs

end Orientation
