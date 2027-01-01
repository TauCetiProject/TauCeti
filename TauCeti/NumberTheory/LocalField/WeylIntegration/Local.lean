/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Subalgebra.WeylDiscriminant
public import TauCeti.NumberTheory.LocalField.Haar.UnitGroup
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.RingTheory.NormTrace.Prod
import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.Topology.MetricSpace.Ultra.Prod

/-!
# The Weyl integration formula near a point

Let `A` be a finite-dimensional algebra over a nonarchimedean local field `K`, with the module
topology, let `E` be a commutative subalgebra, and let `T` be the group of the units of `E`. The
Weyl integration formula computes the Jacobian of `(x, t) ↦ x⁻¹ t x` as a map from `T ∖ Aˣ × T` to
`Aˣ`. This file proves a version in which the quotient is replaced by a second coordinate.

Let `P : A → E` be linear over `E` from the left, for instance a projection, and let `g : A`. On
the open set of the `(x, t)` for which `P (x g)` is a unit and the Weyl discriminant `D(t)` is not
zero, let

`Θ(x, t) = (x⁻¹ t x, P (x g))`.

Left translation of `x` by `s ∈ T` fixes the first component if `s t = t s`, and multiplies the
second by `s`, so the second component is a coordinate along the orbits of `T`. The source and
target of `Θ` both lie in the group `Aˣ × T`, which is open in the algebra `A × E`. The determinant
of the derivative follows from the block-triangular form that it takes at `x = 1`, where `P` can be
taken to be a projection, after exchanging the two components in `E`. The Jacobian for the Haar
measure of `Aˣ × T` is `|D(t)|`. No hypothesis on the characteristic of `K`, and none of
separability or unimodularity, is needed.

## Main results

* `Subalgebra.continuous_weylDiscriminant`: the Weyl discriminant is continuous.
* `Subalgebra.exists_isLocalHomeomorph_conj_prod`: `Θ` is a local homeomorphism with Jacobian
  `|D(t)|`.

## References

* R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, §7,
  for the formula on the Lie algebra.
-/

public section

open MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal

namespace Subalgebra

section Continuity

variable {K A : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [TopologicalSpace A] [IsModuleTopology K A]

/-- The Weyl discriminant is a continuous function on the torus. -/
theorem continuous_weylDiscriminant (E : Subalgebra K A) : Continuous E.weylDiscriminant := by
  obtain ⟨S, hS⟩ := E.toSubmodule.exists_isCompl
  let P : A →ₗ[K] A := E.toSubmodule.projection S hS
  have hP (e : A) (he : e ∈ E) : P e = e := Submodule.projection_apply_of_mem_left hS he
  have hPE (a : A) : P a ∈ E := Submodule.projection_apply_mem hS a
  let φ (t : E.toSubmonoid.units) : A →ₗ[K] A :=
    LinearMap.mulLeft K (t : Aˣ)⁻¹.val * LinearMap.mulRight K (t : Aˣ).val
  -- Extend the action on `A ⧸ E` by the identity of `E`.
  have hD (t : E.toSubmonoid.units) : E.weylDiscriminant t =
      LinearMap.det (P + (1 - P) * (1 - φ t)) := by
    set ψ := P + (1 - P) * (1 - φ t)
    have hψ (a : A) : ψ a = P a + ((a - (t : Aˣ)⁻¹.val * (a * (t : Aˣ).val)) -
      P (a - (t : Aˣ)⁻¹.val * (a * (t : Aˣ).val))) := rfl
    have hE (e : A) (he : e ∈ E) : ψ e = e := by
      have hmem : (t : Aˣ)⁻¹.val * (e * (t : Aˣ).val) ∈ E :=
        E.mul_mem t.property.2 (E.mul_mem he t.property.1)
      rw [hψ, hP e he, hP _ (E.sub_mem he hmem), sub_self, add_zero]
    have hle : E.toSubmodule ≤ E.toSubmodule.comap ψ := fun e he ↦ by
      rw [Submodule.mem_comap, hE e he]
      exact he
    have hres : ψ.restrict hle = LinearMap.id :=
      LinearMap.ext fun e ↦ Subtype.ext (hE e e.property)
    rw [LinearMap.det_eq_det_mul_det E.toSubmodule ψ hle, hres, LinearMap.det_id, one_mul,
      weylDiscriminant_def]
    congr 1
    refine Submodule.linearMap_qext _ (LinearMap.ext fun a ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.eq, hψ]
    have h : P (a - (t : Aˣ)⁻¹.val * (a * (t : Aˣ).val)) - P a ∈ E.toSubmodule :=
      E.sub_mem (hPE _) (hPE _)
    convert h using 1
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mulLeftRight_apply, mul_assoc]
    abel
  have hl : Continuous (LinearMap.mulLeft K : A → Module.End K A) :=
    IsModuleTopology.continuous_of_linearMap (LinearMap.mul K A)
  have hr : Continuous (LinearMap.mulRight K : A → Module.End K A) :=
    IsModuleTopology.continuous_of_linearMap (LinearMap.mul K A).flip
  have hφ : Continuous φ :=
    (hl.comp (Units.continuous_coe_inv.comp continuous_subtypeVal)).mul
      (hr.comp (Units.continuous_val.comp continuous_subtypeVal))
  exact (continuous_linearMap_det.comp (continuous_const.add
    (continuous_const.mul (continuous_const.sub hφ)))).congr fun t ↦ (hD t).symm

omit [IsTopologicalRing K] in
/-- The absolute value of the Weyl discriminant is a continuous function on the torus. -/
theorem continuous_normalizedAbsoluteValue_weylDiscriminant [ValuativeRel K]
    [IsNonarchimedeanLocalField K] (E : Subalgebra K A) :
    Continuous fun t ↦ (normalizedAbsoluteValue K (E.weylDiscriminant t) : ℝ≥0) := by
  have habs : Continuous fun a : K ↦ (normalizedAbsoluteValue K a : ℝ≥0) :=
    NNReal.isEmbedding_coe.continuous_iff.2 continuous_normalizedAbsoluteValue
  exact habs.comp E.continuous_weylDiscriminant

end Continuity

section Jacobian

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {E : Subalgebra K A}

/-- The derivative of `(x, t) ↦ (x⁻¹ t x, P (x g))` at `(x, t)`. -/
private noncomputable def conjProjDeriv (P : A →ₗ[K] E) (g : A) (x : Aˣ) (t : E) :
    A × E →ₗ[K] A × E :=
  (LinearMap.mulLeftRight K (x⁻¹.val, x.val) ∘ₗ
    (E.val.toLinearMap ∘ₗ LinearMap.snd K A E +
      (LinearMap.mulLeft K (t : A) - LinearMap.mulRight K (t : A)) ∘ₗ
        LinearMap.mulRight K x⁻¹.val ∘ₗ LinearMap.fst K A E)).prod
    (P ∘ₗ LinearMap.mulRight K g ∘ₗ LinearMap.fst K A E)

private theorem conjProjDeriv_apply (P : A →ₗ[K] E) (g : A) (x : Aˣ) (t : E) (p : A × E) :
    conjProjDeriv P g x t p =
      (x⁻¹.val * (p.2 + (t * (p.1 * x⁻¹.val) - p.1 * x⁻¹.val * t)) * x, P (p.1 * g)) :=
  rfl

variable [FiniteDimensional K A] [IsMulCommutative E]

/-- For a projection `P`, the derivative at `x = 1` is block triangular after the exchange of the
two components along `E`. -/
private theorem det_conjProjDeriv_one_sq {P : A →ₗ[K] E} (hP : ∀ e : E, P e = e) (t : E) :
    LinearMap.det (conjProjDeriv P 1 1 t) ^ 2 =
      LinearMap.det (E.val.toLinearMap ∘ₗ P +
        (LinearMap.mulLeft K (t : A) - LinearMap.mulRight K (t : A))) ^ 2 := by
  let σ : A × E →ₗ[K] A × E :=
    (LinearMap.fst K A E - E.val.toLinearMap ∘ₗ P ∘ₗ LinearMap.fst K A E +
      E.val.toLinearMap ∘ₗ LinearMap.snd K A E).prod (P ∘ₗ LinearMap.fst K A E)
  have hσ (p : A × E) : σ p = (p.1 - P p.1 + p.2, P p.1) := rfl
  have hσσ : LinearMap.det σ ^ 2 = 1 := by
    have h : σ ∘ₗ σ = LinearMap.id := LinearMap.ext fun p ↦ by simp [hσ, hP]
    rw [pow_two, ← LinearMap.det_comp, h, LinearMap.det_id]
  have hcomm (a : E) : (t : A) * a = a * t := setLike_mul_comm (s := E) t.property a.property
  have hM (p : A × E) :
      (conjProjDeriv P 1 1 t ∘ₗ σ) p = (P p.1 + (t * p.1 - p.1 * t), p.2) := by
    rw [LinearMap.comp_apply, hσ, conjProjDeriv_apply]
    refine Prod.ext ?_ (by simp [hP])
    simp only [inv_one, Units.val_one, mul_one, one_mul, mul_add, mul_sub, add_mul, sub_mul, hcomm]
    abel
  have h1 : LinearMap.fst K A E ∘ₗ (conjProjDeriv P 1 1 t ∘ₗ σ) ∘ₗ LinearMap.inl K A E =
      E.val.toLinearMap ∘ₗ P + (LinearMap.mulLeft K (t : A) - LinearMap.mulRight K (t : A)) :=
    LinearMap.ext fun a ↦ congrArg Prod.fst (hM (a, 0))
  have h2 : LinearMap.snd K A E ∘ₗ (conjProjDeriv P 1 1 t ∘ₗ σ) ∘ₗ LinearMap.inr K A E =
      LinearMap.id :=
    LinearMap.ext fun a ↦ congrArg Prod.snd (hM (0, a))
  have hdet := LinearMap.det_eq_det_mul_det_of_fst_apply_inr (g := conjProjDeriv P 1 1 t ∘ₗ σ)
    fun y ↦ by simp [hM]
  rw [h1, h2, LinearMap.det_comp, LinearMap.det_id, mul_one] at hdet
  rw [← mul_one (_ ^ 2), ← hσσ, ← mul_pow, hdet]

/-- The square of the Jacobian of `(x, t) ↦ (x⁻¹ t x, P (x g))`, which determines it up to sign. -/
private theorem det_conjProjDeriv_mul_norm_sq {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) {g : A} {x : Aˣ} (hx : IsUnit (P (x * g)))
    (t : E.toSubmonoid.units) :
    (LinearMap.det (conjProjDeriv P g x ⟨(t : Aˣ), E.val_mem_of_units t⟩) *
        (Algebra.norm K (x : A) * Algebra.norm K (⟨(t : Aˣ), E.val_mem_of_units t⟩ : E))) ^ 2 =
      (E.weylDiscriminant t * (Algebra.norm K (t : Aˣ).val * Algebra.norm K (P (x * g)))) ^ 2 := by
  set e : E := ⟨(t : Aˣ), E.val_mem_of_units t⟩
  -- The map `a ↦ P (a x g) / P (x g)` is a projection.
  obtain ⟨v, hv⟩ := hx
  let Q : A →ₗ[K] E := LinearMap.mulLeft K v⁻¹.val ∘ₗ P ∘ₗ LinearMap.mulRight K (x * g)
  have hQ (a : A) : Q a = v⁻¹.val * P (a * (x * g)) := rfl
  have hQE (a : E) : Q a = a := by
    have hcomm : a * v = v * a := Subtype.ext (setLike_mul_comm (s := E) a.property v.val.property)
    rw [hQ, hPl, ← hv, hcomm, Units.inv_mul_cancel_left]
  have hfactor : conjProjDeriv P g x e ∘ₗ (LinearMap.mulRight K (x : A)).prodMap LinearMap.id =
      (LinearMap.mulLeft K x⁻¹.val ∘ₗ LinearMap.mulRight K (x : A)).prodMap
        (LinearMap.mulLeft K (P (x * g))) ∘ₗ conjProjDeriv Q 1 1 e := by
    refine LinearMap.ext fun p ↦ ?_
    simp [conjProjDeriv_apply, hQ, ← hv, mul_assoc]
  have hx0 : LinearMap.det (LinearMap.mulRight K (x : A)) ≠ 0 := by
    have h : LinearMap.mulRight K (x : A) ∘ₗ LinearMap.mulRight K x⁻¹.val = LinearMap.id :=
      LinearMap.ext fun a ↦ by simp
    intro h0
    simpa [h0] using congrArg LinearMap.det h
  have hxinv : LinearMap.det (LinearMap.mulLeft K x⁻¹.val) * Algebra.norm K (x : A) = 1 := by
    rw [show LinearMap.det (LinearMap.mulLeft K x⁻¹.val) = Algebra.norm K x⁻¹.val from rfl,
      ← map_mul, Units.inv_mul, map_one]
  have hdet := congrArg LinearMap.det hfactor
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap,
    LinearMap.det_comp, LinearMap.det_id, mul_one, mul_right_comm _ _ (LinearMap.det
      (LinearMap.mulLeft K (P (x * g)))), mul_right_comm] at hdet
  have hdet' := mul_right_cancel₀ hx0 hdet
  have h2 : LinearMap.det (E.val.toLinearMap ∘ₗ Q +
      (LinearMap.mulLeft K (e : A) - LinearMap.mulRight K (e : A))) * Algebra.norm K e =
        E.weylDiscriminant t * Algebra.norm K (t : Aˣ).val :=
    E.det_add_mulLeft_sub_mulRight_mul_norm hQE t
  have h3 : LinearMap.det (LinearMap.mulLeft K (P (x * g))) = Algebra.norm K (P (x * g)) := rfl
  calc _ = (LinearMap.det (LinearMap.mulLeft K x⁻¹.val) * Algebra.norm K (x : A)) ^ 2 *
        LinearMap.det (conjProjDeriv Q 1 1 e) ^ 2 * Algebra.norm K e ^ 2 *
          Algebra.norm K (P (x * g)) ^ 2 := by rw [hdet', h3]; ring
    _ = (LinearMap.det (E.val.toLinearMap ∘ₗ Q +
        (LinearMap.mulLeft K (e : A) - LinearMap.mulRight K (e : A))) * Algebra.norm K e) ^ 2 *
          Algebra.norm K (P (x * g)) ^ 2 := by rw [hxinv, det_conjProjDeriv_one_sq hQE]; ring
    _ = _ := by rw [h2]; ring

private theorem det_conjProjDeriv_ne_zero {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) {g : A} {x : Aˣ} {t : E.toSubmonoid.units}
    (hx : IsUnit (P (x * g))) (ht : E.weylDiscriminant t ≠ 0) :
    LinearMap.det (conjProjDeriv P g x ⟨(t : Aˣ), E.val_mem_of_units t⟩) ≠ 0 := by
  intro h0
  have h := det_conjProjDeriv_mul_norm_sq hPl hx t
  rw [h0, zero_mul, zero_pow two_ne_zero] at h
  exact pow_ne_zero 2 (mul_ne_zero ht (mul_ne_zero ((t : Aˣ).isUnit.map (Algebra.norm K)).ne_zero
    (hx.map (Algebra.norm K)).ne_zero)) h.symm

end Jacobian

section ChangeOfVariables

/-- The statement of `Subalgebra.exists_isLocalHomeomorph_conj_prod`, which depends on the
topologies of `K` and `A`. -/
private def ConjProdFormula {K A : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Ring A] [Algebra K A] [TopologicalSpace A] [MeasurableSpace Aˣ]
    {E : Subalgebra K A} (P : A →ₗ[K] E) (g : A) (μ : Measure (Aˣ × E.toSubmonoid.units)) : Prop :=
  ∃ Θ : {p : Aˣ × E.toSubmonoid.units | IsUnit (P (p.1 * g)) ∧ E.weylDiscriminant p.2 ≠ 0} →
      Aˣ × E.toSubmonoid.units,
    (∀ p, (Θ p).1 = p.val.1⁻¹ * p.val.2 * p.val.1 ∧
      ((Θ p).2 : Aˣ).val = P (p.val.1 * g)) ∧ IsLocalHomeomorph Θ ∧
    ∀ G : Aˣ × E.toSubmonoid.units → ℝ≥0∞, Measurable G →
      ∫⁻ p in {p : Aˣ × E.toSubmonoid.units |
          IsUnit (P (p.1 * g)) ∧ E.weylDiscriminant p.2 ≠ 0},
        (normalizedAbsoluteValue K (E.weylDiscriminant p.2) : ℝ≥0) * G p ∂μ =
      ∫⁻ q, ∑' p : Θ ⁻¹' {q}, G p ∂μ

variable {K A : Type*} [NontriviallyNormedField K] [NormedRing A] [NormedAlgebra K A]
  [FiniteDimensional K A] [CompleteSpace A] {E : Subalgebra K A}

/-- The map `(x, t) ↦ (x⁻¹ t x, P (x g))` has the strict derivative `conjProjDeriv`. -/
private theorem hasStrictFDerivAt_conjProj [CompleteSpace K] (P : A →ₗ[K] E) (g : A) (x : Aˣ)
    (t : E) :
    HasStrictFDerivAt (fun p : A × E ↦ (Ring.inverse p.1 * p.2 * p.1, P (p.1 * g)))
      (conjProjDeriv P g x t).toContinuousLinearMap ((x : A), t) := by
  have h1 : HasStrictFDerivAt (fun p : A × E ↦ p.1) (ContinuousLinearMap.fst K A E) ((x : A), t) :=
    hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun p : A × E ↦ (p.2 : A))
      (E.val.toLinearMap ∘ₗ LinearMap.snd K A E).toContinuousLinearMap ((x : A), t) :=
    (E.val.toLinearMap ∘ₗ LinearMap.snd K A E).toContinuousLinearMap.hasStrictFDerivAt
  have h3 : HasStrictFDerivAt (fun p : A × E ↦ P (p.1 * g))
      (P ∘ₗ LinearMap.mulRight K g ∘ₗ LinearMap.fst K A E).toContinuousLinearMap ((x : A), t) :=
    (P ∘ₗ LinearMap.mulRight K g ∘ₗ LinearMap.fst K A E).toContinuousLinearMap.hasStrictFDerivAt
  have h0 := (hasStrictFDerivAt_ringInverse (𝕜 := K) x).comp ((x : A), t) h1
  refine (((h0.mul' h2).mul' h1).prodMk h3).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  refine Prod.ext (?_ : _ = (conjProjDeriv P g x t p).1) rfl
  rw [conjProjDeriv_apply]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  simp [mul_assoc]
  abel

/-- The inclusion of `Aˣ × T` in `A × E`. -/
private def unitsProdHom (E : Subalgebra K A) : Aˣ × E.toSubmonoid.units →* A × E :=
  (Units.coeHom A).prodMap
    (((Units.coeHom A).comp E.toSubmonoid.units.subtype).codRestrict E E.val_mem_of_units)

omit [FiniteDimensional K A] [CompleteSpace A] in
private theorem unitsProdHom_apply (p : Aˣ × E.toSubmonoid.units) :
    unitsProdHom E p = ((p.1 : A), ⟨(p.2 : Aˣ), E.val_mem_of_units p.2⟩) :=
  rfl

private theorem isOpenEmbedding_unitsProdHom : IsOpenEmbedding (unitsProdHom E) := by
  refine Units.isOpenEmbedding_val.prodMap (g := fun t : E.toSubmonoid.units ↦
    (⟨(t : Aˣ), E.val_mem_of_units t⟩ : E)) ⟨?_, ?_⟩
  · exact (Units.isOpenEmbedding_val.isEmbedding.comp .subtypeVal).of_comp
      (by fun_prop) continuous_subtypeVal
  · convert Units.isOpenEmbedding_val.isOpen_range.preimage (continuous_subtypeVal (p := (· ∈ E)))
    ext e
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨u, hu⟩
      exact ⟨⟨u, E.mem_units_iff_val_mem.2 (hu ▸ e.property)⟩, Subtype.ext hu⟩

variable [ValuativeRel K] [IsNonarchimedeanLocalField K] [IsUltrametricDist A]
  [IsMulCommutative E]

omit [CompleteSpace A] [IsUltrametricDist A] in
private theorem normalizedAbsoluteValue_det_conjProjDeriv {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) {g : A} {x : Aˣ} (hx : IsUnit (P (x * g)))
    (t : E.toSubmonoid.units) :
    (normalizedAbsoluteValue K (LinearMap.det
        (conjProjDeriv P g x ⟨(t : Aˣ), E.val_mem_of_units t⟩)) : ℝ≥0) *
      (normalizedAbsoluteValue K (Algebra.norm K (unitsProdHom E (x, t))) : ℝ≥0) =
    (normalizedAbsoluteValue K (E.weylDiscriminant t) : ℝ≥0) * (normalizedAbsoluteValue K
      (Algebra.norm K ((x⁻¹.val * (t : Aˣ) * x, P (x * g)) : A × E)) : ℝ≥0) := by
  have hN : Algebra.norm K (x⁻¹.val * (t : Aˣ) * x) = Algebra.norm K (t : Aˣ).val := by
    rw [map_mul, mul_comm, ← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have h := det_conjProjDeriv_mul_norm_sq hPl hx t
  rw [unitsProdHom_apply, Algebra.norm_prod, Algebra.norm_prod, hN, ← NNRat.cast_mul,
    ← NNRat.cast_mul, ← map_mul, ← map_mul]
  congr 1
  refine (pow_left_inj₀ zero_le zero_le two_ne_zero).1 ?_
  rw [← map_pow, ← map_pow, h]

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The statement of `Subalgebra.exists_isLocalHomeomorph_conj_prod` for an algebra with an
ultrametric norm. -/
private theorem conjProdFormula_of_normed {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) (g : A)
    (μ : Measure (Aˣ × E.toSubmonoid.units)) [μ.IsHaarMeasure] : ConjProdFormula P g μ := by
  classical
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := A)
  have : ProperSpace A := FiniteDimensional.proper K A
  have : CompleteSpace E := FiniteDimensional.completeSpace K E
  have : SecondCountableTopology Aˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  set U := {p : Aˣ × E.toSubmonoid.units | IsUnit (P (p.1 * g)) ∧ E.weylDiscriminant p.2 ≠ 0}
  have hU : IsOpen U := by
    have hPc : Continuous P := P.continuous_of_finiteDimensional
    refine (Units.isOpen.preimage (f := fun p : Aˣ × E.toSubmonoid.units ↦ P (p.1 * g))
      (by fun_prop)).inter (isOpen_ne.preimage (E.continuous_weylDiscriminant.comp continuous_snd))
  choose τ hτ using fun p : U ↦ E.exists_units_val_eq_of_isUnit p.property.1
  let Θ (p : U) : Aˣ × E.toSubmonoid.units := (p.val.1⁻¹ * p.val.2 * p.val.1, τ p)
  let θ (p : A × E) : A × E := (Ring.inverse p.1 * p.2 * p.1, P (p.1 * g))
  let L (p : Aˣ × E.toSubmonoid.units) : A × E →L[K] A × E :=
    (conjProjDeriv P g p.1 ⟨(p.2 : Aˣ), E.val_mem_of_units p.2⟩).toContinuousLinearMap
  have hΘ (p : U) : unitsProdHom E (Θ p) =
      (p.val.1⁻¹.val * (p.val.2 : Aˣ) * p.val.1, P (p.val.1 * g)) :=
    Prod.ext rfl (Subtype.ext (hτ p))
  have hdet (p) (hp : p ∈ U) : (L p).det ≠ 0 := det_conjProjDeriv_ne_zero hPl hp.1 hp.2
  let θ' (p : Aˣ × E.toSubmonoid.units) : (A × E) ≃L[K] (A × E) :=
    if h : (L p).det ≠ 0 then (L p).toContinuousLinearEquivOfDetNeZero h else .refl K (A × E)
  have hθ' (p) (hp : p ∈ U) : (θ' p : (A × E) →L[K] (A × E)) = L p := by
    simp only [θ', dite_eq_left (hdet p hp)]
    exact ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hθ (p) (hp : p ∈ U) :
      HasStrictFDerivAt θ (θ' p : (A × E) →L[K] (A × E)) (unitsProdHom E p) := by
    rw [hθ' p hp]
    exact hasStrictFDerivAt_conjProj P g p.1 _
  have hΘθ (p : U) : unitsProdHom E (Θ p) = θ (unitsProdHom E p) := by
    rw [hΘ, unitsProdHom_apply]
    simp only [θ, Ring.inverse_unit]
  have hδ : Measurable fun p : Aˣ × E.toSubmonoid.units ↦
      (normalizedAbsoluteValue K (E.weylDiscriminant p.2) : ℝ≥0) :=
    (E.continuous_normalizedAbsoluteValue_weylDiscriminant.comp continuous_snd).measurable
  refine ⟨Θ, fun p ↦ ⟨rfl, hτ p⟩,
    isLocalHomeomorph_of_hasStrictFDerivAt isOpenEmbedding_unitsProdHom hU hΘθ hθ, fun G hG ↦ ?_⟩
  refine setLIntegral_mul_eq_lintegral_tsum_fiber_of_hasStrictFDerivAt
    isOpenEmbedding_unitsProdHom μ hU hΘθ hθ hδ (fun p ↦ ?_) hG
  have h := normalizedAbsoluteValue_det_conjProjDeriv hPl p.property.1 p.val.2
  rw [← hΘ p] at h
  convert h using 4
  exact congrArg (fun f : (A × E) →L[K] (A × E) ↦ LinearMap.det (f : A × E →ₗ[K] A × E))
    (hθ' p p.property)

end ChangeOfVariables

/-- The topology of a normed algebra, for any norm. -/
private theorem isModuleTopology_of_normedRing {K A : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [NormedRing A] [NormedAlgebra K A] [FiniteDimensional K A] :
    IsModuleTopology K A :=
  isModuleTopologyOfFiniteDimensional

open scoped Matrix.Norms.Elementwise in
/-- The statement of `Subalgebra.exists_isLocalHomeomorph_conj_prod` for a normed field. The module
topology of `A` is that of the largest matrix entry in the regular representation. -/
private theorem conjProdFormula_of_normedField {K A : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [ValuativeRel K] [IsNonarchimedeanLocalField K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [tA : TopologicalSpace A] [IsModuleTopology K A] [MeasurableSpace Aˣ]
    [BorelSpace Aˣ] {E : Subalgebra K A} [IsMulCommutative E] {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) (g : A)
    (μ : Measure (Aˣ × E.toSubmonoid.units)) [μ.IsHaarMeasure] : ConjProdFormula P g μ := by
  let b := Module.finBasis K A
  let _ : NormedRing (Matrix (Fin (Module.finrank K A)) (Fin (Module.finrank K A)) K) :=
    Matrix.elementwiseNormedRing
  let N : NormedRing A := NormedRing.induced A _ (Algebra.leftMulMatrix b)
    (Algebra.leftMulMatrix_injective b)
  let _ : NormedAlgebra K A :=
    { norm_smul_le := fun r a ↦ by
        refine (congrArg norm (map_smul (Algebra.leftMulMatrix b) r a)).trans_le ?_
        exact norm_smul_le r (Algebra.leftMulMatrix b a) }
  have hmod : @IsModuleTopology K _ A _ _ N.toUniformSpace.toTopologicalSpace :=
    @isModuleTopology_of_normedRing K A _ _ N _ _
  have hA : tA = N.toUniformSpace.toTopologicalSpace :=
    (_root_.eq_moduleTopology K A).trans
      (@_root_.eq_moduleTopology K _ A _ _ N.toUniformSpace.toTopologicalSpace hmod).symm
  subst hA
  have : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    fun x y ↦ (congrArg norm (map_add (Algebra.leftMulMatrix b) x y)).trans_le
      (IsUltrametricDist.norm_add_le_max _ _)
  have : CompleteSpace A := FiniteDimensional.completeSpace K A
  exact conjProdFormula_of_normed hPl g μ

section Topological

variable {K A : Type*} [Field K] [ValuativeRel K] [tK : TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Ring A] [Algebra K A] [FiniteDimensional K A]
  [TopologicalSpace A] [IsModuleTopology K A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  {E : Subalgebra K A} [IsMulCommutative E]

/-- **The Weyl integration formula near a point.** Let `P : A → E` be a map that is linear over
`E` from the left, for instance a projection. On the open set of the `(x, t)` in `Aˣ × T` for
which `P (x g)` is a unit and `D(t) ≠ 0`, the map `(x, t) ↦ (x⁻¹ t x, P (x g))` to `Aˣ × T` is a
local homeomorphism, and its Jacobian for the Haar measures is `|D(t)|`. -/
theorem exists_isLocalHomeomorph_conj_prod {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) (g : A)
    (μ : Measure (Aˣ × E.toSubmonoid.units)) [μ.IsHaarMeasure] :
    ∃ Θ : {p : Aˣ × E.toSubmonoid.units | IsUnit (P (p.1 * g)) ∧ E.weylDiscriminant p.2 ≠ 0} →
        Aˣ × E.toSubmonoid.units,
      (∀ p, (Θ p).1 = p.val.1⁻¹ * p.val.2 * p.val.1 ∧
        ((Θ p).2 : Aˣ).val = P (p.val.1 * g)) ∧ IsLocalHomeomorph Θ ∧
      ∀ G : Aˣ × E.toSubmonoid.units → ℝ≥0∞, Measurable G →
        ∫⁻ p in {p : Aˣ × E.toSubmonoid.units |
            IsUnit (P (p.1 * g)) ∧ E.weylDiscriminant p.2 ≠ 0},
          (normalizedAbsoluteValue K (E.weylDiscriminant p.2) : ℝ≥0) * G p ∂μ =
        ∫⁻ q, ∑' p : Θ ⁻¹' {q}, G p ∂μ := by
  -- The topology of `K` is that of its normalized absolute value.
  have key (t : TopologicalSpace K) (_ : IsNonarchimedeanLocalField K) (_ : IsModuleTopology K A)
      (ht : t = @normalizedNormedFieldTopology K _ _ tK _) : ConjProdFormula P g μ := by
    subst ht
    let _ := @normalizedNontriviallyNormedField K _ _ tK _
    have : IsUltrametricDist K := @normalizedNormedField_isUltrametricDist K _ _ tK _
    exact conjProdFormula_of_normedField hPl g μ
  exact key tK inferInstance inferInstance (normalizedNormedField_topology_eq K).symm

end Topological

end Subalgebra
