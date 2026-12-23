/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Idele.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Cartan
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Smith support and determinant divisors in local frames

A family of rational matrices invertible over almost every valuation ring describes
local changes of frame in a fixed generic fibre. Its singular support uses the entire
Smith type, since the determinant alone can miss cancelling exponents. The determinant
idele gives the divisor, with coefficient the sum of those exponents.

A single rational invertible matrix is integral with integral inverse almost everywhere,
so it gives a diagonal family of frames.

For an automorphism `σ`, the target frame at `P` comes from `σ⁻¹ • P`. Passing to these
frames changes the determinant divisor by a difference of two divisors of equal degree.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definitions 1.6 and 1.7 in arXiv:1506.06718v2.
-/

public noncomputable section

open Matrix Filter
open scoped RestrictedProduct

namespace TauCeti

variable (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ)

/-- Rational frame matrices at all places, integral with integral inverse almost everywhere. -/
abbrev LocalFrames :=
  Πʳ (P : Place k F), [GL (Fin n) F,
    (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap P.integers F)).range]

namespace Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A rational invertible matrix and its inverse are integral at all but finitely many places. -/
theorem eventually_mem_range_map_algebraMap_integers
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hF : IsFunctionField K F) (A : GL ι F) :
    ∀ᶠ (P : Place K F) in cofinite,
      A ∈ (Matrix.GeneralLinearGroup.map (algebraMap P.integers F)).range := by
  have h (g : GL ι F) : ∀ᶠ (P : Place K F) in cofinite, ∀ i j, g.val i j ∈ P.integers := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    filter_upwards [(finite_setOf_ord_neg hF (g.val i j)).compl_mem_cofinite] with P hP
    exact P.mem_integers_iff_ord_nonneg.mpr (le_of_not_gt hP)
  filter_upwards [h A, h A⁻¹] with P hA hB
  have he : algebraMap P.integers F = P.integers.toSubring.subtype :=
    RingHom.ext fun x ↦ ValuationSubring.algebraMap_apply _ x
  rw [he]
  exact (Matrix.GeneralLinearGroup.mem_range_map_subtype_iff P.integers.toSubring).mpr ⟨hA, hB⟩

end Place

namespace LocalFrames

variable {k F n}

open Matrix.GeneralLinearGroup

/-- Only finitely many places have nontrivial Smith type. -/
theorem finite_setOf_cartanExponents_ne_zero (G : LocalFrames k F n) :
    {P : Place k F | (G P).cartanExponents P.integers ≠ 0}.Finite :=
  Filter.eventually_cofinite.mp <| (RestrictedProduct.eventually _ _ G).mono fun P h ↦
    (cartanExponents_eq_zero_iff (R := P.integers) (G P)).mpr h

/-- The finite set of places with at least one nonzero Smith exponent, even if the sum vanishes. -/
def singularSupport (G : LocalFrames k F n) : Finset (Place k F) :=
  G.finite_setOf_cartanExponents_ne_zero.toFinset

@[simp, grind =]
theorem mem_singularSupport (G : LocalFrames k F n) (P : Place k F) :
    P ∈ G.singularSupport ↔ (G P).cartanExponents P.integers ≠ 0 :=
  Set.Finite.mem_toFinset _

@[simp]
theorem singularSupport_one : singularSupport (1 : LocalFrames k F n) = ∅ := by
  ext P
  simp

@[simp]
theorem singularSupport_inv (G : LocalFrames k F n) : singularSupport G⁻¹ = G.singularSupport := by
  ext P
  simp only [mem_singularSupport, RestrictedProduct.inv_apply, ne_eq, cartanExponents_eq_zero_iff,
    Subgroup.inv_mem_iff]

/-- A single rational change of frame at every place. -/
def ofRational (hF : IsFunctionField k F) : GL (Fin n) F →* LocalFrames k F n :=
  rationalDiagonal (fun _ ↦ MonoidHom.id _) _
    (Place.eventually_mem_range_map_algebraMap_integers hF)

@[simp]
theorem ofRational_apply (hF : IsFunctionField k F) (A : GL (Fin n) F) (P : Place k F) :
    ofRational hF A P = A := rationalDiagonal_apply _ _ _ A P

/-- The determinant idele obtained by embedding each determinant into the completion. -/
def detIdele : LocalFrames k F n →* IdeleGroup k F :=
  restrictedProductMap
    (fun P : Place k F ↦ (Matrix.GeneralLinearGroup.map (n := Fin n)
      (algebraMap P.integers F)).range)
    (fun P ↦ P.completionPlace.integers.unitGroup)
    (fun P ↦ (Units.map (P.completionEmbedding : F →* P.Completion)).comp
      Matrix.GeneralLinearGroup.det) (Eventually.of_forall fun P g hg ↦ by
        apply (P.completionPlace.mem_unitGroup_iff_ord_eq_zero _).mpr
        have h := (cartanExponents_eq_zero_iff (R := P.integers) g).mpr hg
        simp [val_det_apply, ← P.sum_cartanExponents_eq_ord_det, h])

@[simp]
theorem detIdele_apply (G : LocalFrames k F n) (P : Place k F) :
    detIdele G P = Units.map (P.completionEmbedding : F →* P.Completion)
      (Matrix.GeneralLinearGroup.det (G P)) := by
  rw [detIdele, restrictedProductMap_apply, MonoidHom.comp_apply]

/-- A rational frame gives the principal idele of its determinant. -/
@[simp]
theorem detIdele_ofRational (hF : IsFunctionField k F) (A : GL (Fin n) F) :
    detIdele (ofRational hF A) = IdeleGroup.unitEmbedding hF (Matrix.GeneralLinearGroup.det A) := by
  rw [← MonoidHom.comp_apply, detIdele, ofRational, restrictedProductMap_comp_rationalDiagonal]
  ext P
  simp

/-- The determinant divisor of a family of frames. -/
def detDivisor (G : LocalFrames k F n) : Divisor k F :=
  IdeleGroup.divisor (detIdele G)

theorem detDivisor_def (G : LocalFrames k F n) :
    detDivisor G = IdeleGroup.divisor (detIdele G) := (rfl)

/-- Each coefficient is the sum of the ordered Cartan exponents at that place. -/
@[simp]
theorem coeff_detDivisor (G : LocalFrames k F n) (P : Place k F) :
    (detDivisor G).coeff P = ∑ i, (G P).cartanExponents P.integers i := by
  rw [detDivisor, IdeleGroup.coeff_divisor, P.sum_cartanExponents_eq_ord_det]
  simp [val_det_apply]

/-- A nonzero determinant order detects a nontrivial Smith type. -/
theorem mem_singularSupport_of_coeff_detDivisor_ne_zero (G : LocalFrames k F n) (P : Place k F)
    (h : (detDivisor G).coeff P ≠ 0) : P ∈ G.singularSupport := by
  rw [mem_singularSupport]
  intro hz
  exact h (by simp [hz])

/-- The support of the determinant divisor lies in the singular support. -/
theorem support_detDivisor_subset_singularSupport (G : LocalFrames k F n) :
    (detDivisor G).support ⊆ G.singularSupport := by
  intro P hP
  exact mem_singularSupport_of_coeff_detDivisor_ne_zero G P
    (AlgebraicGeometry.WeilDivisor.mem_support_iff.mp hP)

@[simp]
theorem detDivisor_one : detDivisor (1 : LocalFrames k F n) = 0 := by
  simp [detDivisor]

@[simp]
theorem detDivisor_mul (G H : LocalFrames k F n) :
    detDivisor (G * H) = detDivisor G + detDivisor H := by
  simp [detDivisor, IdeleGroup.divisor_mul]

@[simp]
theorem detDivisor_inv (G : LocalFrames k F n) : detDivisor G⁻¹ = -detDivisor G := by
  simp [detDivisor]

@[simp]
theorem detDivisor_ofRational (hF : IsFunctionField k F) (A : GL (Fin n) F) :
    detDivisor (ofRational hF A) = Divisor.principal hF (Matrix.GeneralLinearGroup.det A) := by
  rw [detDivisor, detIdele_ofRational, IdeleGroup.divisor_unitEmbedding]

end LocalFrames

end TauCeti

namespace AlgEquiv

open TauCeti TauCeti.LocalFrames Matrix.GeneralLinearGroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (σ : F ≃ₐ[k] F)

/-- Transport the family along a field automorphism, permuting the places as well. -/
def transportLocalFrames : LocalFrames k F n →* LocalFrames k F n :=
  RestrictedProduct.mapAlongMonoidHom _ _ (σ⁻¹ • ·)
    (MulAction.injective σ⁻¹).tendsto_cofinite
    (fun _ ↦ Matrix.GeneralLinearGroup.map (σ : F →+* F))
    (Eventually.of_forall fun P g hg ↦ by
      apply (cartanExponents_eq_zero_iff (R := P.integers) _).mp
      rw [Place.cartanExponents_map_inv_smul]
      exact (cartanExponents_eq_zero_iff _).mpr hg)

@[simp]
theorem transportLocalFrames_apply (G : LocalFrames k F n) (P : Place k F) :
    transportLocalFrames σ G P = Matrix.GeneralLinearGroup.map (σ : F →+* F) (G (σ⁻¹ • P)) := by
  rw [transportLocalFrames, RestrictedProduct.mapAlongMonoidHom_apply]

@[simp]
theorem transportLocalFrames_one :
    transportLocalFrames (1 : F ≃ₐ[k] F) = MonoidHom.id (LocalFrames k F n) := by
  ext G : 1
  ext P : 1
  rw [transportLocalFrames_apply, MonoidHom.id_apply, inv_one, one_smul]
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, AlgEquiv.one_apply]

theorem transportLocalFrames_mul (τ : F ≃ₐ[k] F) :
    transportLocalFrames (n := n) (σ * τ) =
      (transportLocalFrames σ).comp (transportLocalFrames τ) := by
  ext G : 1
  ext P : 1
  rw [MonoidHom.comp_apply, transportLocalFrames_apply, transportLocalFrames_apply,
    transportLocalFrames_apply,
    _root_.mul_inv_rev, mul_smul]
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, AlgEquiv.mul_apply]

/-- At `P`, the transported family has the ordered Smith exponents of `G` at `σ⁻¹ • P`. -/
theorem cartanExponents_transportLocalFrames_apply (G : LocalFrames k F n) (P : Place k F) :
    (transportLocalFrames σ G P).cartanExponents P.integers =
      (G (σ⁻¹ • P)).cartanExponents (σ⁻¹ • P).integers :=
  by rw [transportLocalFrames_apply, Place.cartanExponents_map_inv_smul]

-- The membership and transport simp lemmas already give this normal form.
theorem mem_singularSupport_transportLocalFrames (G : LocalFrames k F n) (P : Place k F) :
    P ∈ (transportLocalFrames σ G).singularSupport ↔ σ⁻¹ • P ∈ G.singularSupport := by
  rw [mem_singularSupport, mem_singularSupport, cartanExponents_transportLocalFrames_apply]

/-- Transporting a rational frame applies the automorphism to its entries. -/
@[simp]
theorem transportLocalFrames_ofRational (hF : IsFunctionField k F) (A : GL (Fin n) F) :
    transportLocalFrames σ (ofRational hF A) =
      ofRational hF (Matrix.GeneralLinearGroup.map (σ : F →+* F) A) := by
  ext P : 1
  rw [transportLocalFrames_apply, LocalFrames.ofRational_apply, LocalFrames.ofRational_apply]

@[simp]
theorem detDivisor_transportLocalFrames (G : LocalFrames k F n) :
    detDivisor (transportLocalFrames σ G) = σ • detDivisor G := by
  refine AlgebraicGeometry.WeilDivisor.ext fun P ↦ ?_
  rw [AlgebraicGeometry.WeilDivisor.coeff_smul, coeff_detDivisor, coeff_detDivisor,
    cartanExponents_transportLocalFrames_apply]

/-- Change the source frame by `G` and the target frame by its transport. -/
def gaugeLocalFrames (G A : LocalFrames k F n) : LocalFrames k F n :=
  transportLocalFrames σ G * A * G⁻¹

theorem gaugeLocalFrames_def (G A : LocalFrames k F n) :
    gaugeLocalFrames σ G A = transportLocalFrames σ G * A * G⁻¹ := (rfl)

@[simp]
theorem gaugeLocalFrames_apply (G A : LocalFrames k F n) (P : Place k F) :
    gaugeLocalFrames σ G A P =
      Matrix.GeneralLinearGroup.map (σ : F →+* F) (G (σ⁻¹ • P)) * A P * (G P)⁻¹ := by
  simp only [gaugeLocalFrames, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
    transportLocalFrames_apply]

/-- A rational gauge acts simultaneously at all places by the usual matrix formula. -/
@[simp]
theorem gaugeLocalFrames_ofRational (hF : IsFunctionField k F) (G A : GL (Fin n) F) :
    gaugeLocalFrames σ (ofRational hF G) (ofRational hF A) =
      ofRational hF (Matrix.GeneralLinearGroup.map (σ : F →+* F) G * A * G⁻¹) := by
  rw [gaugeLocalFrames, transportLocalFrames_ofRational, map_mul, map_mul, map_inv]

@[simp]
theorem gaugeLocalFrames_one (A : LocalFrames k F n) : gaugeLocalFrames σ 1 A = A := by
  simp [gaugeLocalFrames]

/-- Two consecutive changes of frames compose in matrix order. -/
theorem gaugeLocalFrames_mul (G H A : LocalFrames k F n) :
    gaugeLocalFrames σ (H * G) A = gaugeLocalFrames σ H (gaugeLocalFrames σ G A) := by
  simp [gaugeLocalFrames, mul_assoc]

/-- At a given place, regularity of the source and target changes suffices for invariance
of the entire Smith type. -/
theorem cartanExponents_gaugeLocalFrames (G A : LocalFrames k F n) (P : Place k F)
    (hs : (G P).cartanExponents P.integers = 0)
    (ht : (G (σ⁻¹ • P)).cartanExponents (σ⁻¹ • P).integers = 0) :
    (gaugeLocalFrames σ G A P).cartanExponents P.integers = (A P).cartanExponents P.integers := by
  rw [← cartanExponents_transportLocalFrames_apply σ G P] at ht
  rw [cartanExponents_eq_zero_iff] at hs ht
  rw [gaugeLocalFrames, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
    RestrictedProduct.inv_apply]
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  rw [← hx, ← hy, ← map_inv, cartanExponents_mul_map_right, cartanExponents_mul_map_left]

/-- A gauge regular at both ends of a step preserves singularity at that step. -/
theorem mem_singularSupport_gaugeLocalFrames_iff (G A : LocalFrames k F n) (P : Place k F)
    (hs : P ∉ G.singularSupport) (ht : σ⁻¹ • P ∉ G.singularSupport) :
    P ∈ (gaugeLocalFrames σ G A).singularSupport ↔ P ∈ A.singularSupport := by
  simp only [mem_singularSupport, not_not] at *
  rw [cartanExponents_gaugeLocalFrames σ G A P hs ht]

/-- The determinant divisor changes by a difference of translates. -/
@[simp]
theorem detDivisor_gaugeLocalFrames (G A : LocalFrames k F n) :
    detDivisor (gaugeLocalFrames σ G A) = σ • detDivisor G + detDivisor A - detDivisor G := by
  simp [gaugeLocalFrames, sub_eq_add_neg]

/-- Frame changes preserve determinant degree. -/
@[simp↓]
theorem degree_detDivisor_gaugeLocalFrames (G A : LocalFrames k F n) :
    Divisor.degree (detDivisor (gaugeLocalFrames σ G A)) = Divisor.degree (detDivisor A) := by
  rw [detDivisor_gaugeLocalFrames, map_sub, map_add, Divisor.degree_smul, add_sub_cancel_left]

/-- The determinant divisor of a rational difference matrix in arbitrary local frames
has degree zero, weighted by residue degrees. -/
theorem degree_detDivisor_gaugeLocalFrames_ofRational (hF : IsFunctionField k F)
    (G : LocalFrames k F n) (A : GL (Fin n) F) :
    Divisor.degree (detDivisor (gaugeLocalFrames σ G (ofRational hF A))) = 0 := by
  rw [degree_detDivisor_gaugeLocalFrames, detDivisor_ofRational, Divisor.degree_principal]

end AlgEquiv
