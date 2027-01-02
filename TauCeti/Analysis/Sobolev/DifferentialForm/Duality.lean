/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Codifferential
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Covector
public import TauCeti.Analysis.Sobolev.DifferentialForm.WeakExtDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.InnerProductSpace.Orientation

/-!
# Testing weak exterior derivatives by duality

For locally integrable forms, the coordinate definition of `TauCeti.HasWeakExtDerivOn` is
equivalent to the identity `∫ ⟪ψ, w⟫ = ∫ ⟪δψ, u⟫` for every test form of the next degree.
The test forms use the native alternating maps of `Orientation.testCodifferentialCLM`.
Wrapping their values with `TauCeti.Covector.toCovector` gives the Gram pairing.

A scalar test times the form dual to a wedge of vectors tests exactly one coefficient.
The codifferential differentiates the scalar and omits one vector at a time, recovering
the defining alternating sum. Such tests span the test forms by expansion in an exterior
power basis. This argument works for any measure for which open sets are measurable.

Testing instead with complementary forms gives the equivalent wedge identity
`Module.Basis.hasWeakExtDerivOn_iff_integral_wedge`. Both top forms are evaluated on the same
basis, which need not be orthonormal.

The Hodge star converts this characterization into the dual one for the weak
codifferential. In complementary degrees the sign in `δ⋆φ = (-1) ^ (k + 1) ⋆dφ`
cancels the sign in `d(⋆w) = (-1) ^ (k + 1) ⋆u`. For square-integrable forms this
gives the test identity needed to identify the adjoint of exterior differentiation.

## References

* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2, (2.8).
-/

public section

noncomputable section

open Module MeasureTheory TopologicalSpace TestFunction exteriorPower
open scoped Distributions RealInnerProductSpace

namespace TauCeti

open Covector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} {Ω : Opens V} {k l : ℕ}
  {u : V → Covector V k} {w : V → Covector V (k + 1)}

/-- Integration against a covector field, with the test argument in the native form space. -/
private def testPairing (μ : Measure V) (Ω : Opens V) (u : V → Covector V k) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  integralAgainstBilinCLM (innerSL ℝ) μ u ∘L
    postcompCLM (ofCovectorL V k).symm.toContinuousLinearMap

private theorem testPairing_apply (hu : LocallyIntegrableOn u Ω μ)
    (ψ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    testPairing μ Ω u ψ = ∫ x, ⟪toCovector (ψ x), u x⟫ ∂μ := by
  rw [testPairing, ContinuousLinearMap.comp_apply, integralAgainstBilinCLM_eq_integral hu]
  simp only [innerSL_apply_apply ℝ, postcompCLM_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, ofCovectorL_symm_apply]

private theorem testPairing_ιMulti (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ))
    (v : Fin k → V) :
    testPairing μ Ω u (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ
      (alternatingFormEquiv V k (ιMulti ℝ k v))) φ) =
      ∫ x, φ x • (u x).ofCovector v ∂μ := by
  rw [testPairing_apply hu]
  simp only [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    toCovector_smul, real_inner_smul_left, inner_eq_alternatingFormInner,
    alternatingFormInner_apply, LinearEquiv.symm_apply_apply,
    real_inner_comm _ (ιMulti ℝ k v), inner_alternatingFormEquiv_symm_ιMulti, smul_eq_mul]

variable {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))

private theorem testPairing_testCodifferentialCLM_ιMulti (hkl : k + 1 + l = finrank ℝ V)
    (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ)) (v : Fin (k + 1) → V) :
    testPairing μ Ω u (o.testCodifferentialCLM hkl (postcompCLM
      (ContinuousLinearMap.toSpanSingleton ℝ
        (alternatingFormEquiv V (k + 1) (ιMulti ℝ (k + 1) v))) φ)) =
      -∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
        ∫ x, lineDeriv ℝ (φ : V → ℝ) x (v i) • (u x).ofCovector (i.removeNth v) ∂μ := by
  rw [o.testCodifferentialCLM_postcompCLM_toSpanSingleton_ιMulti]
  simp only [map_neg, map_sum, map_smul, testPairing_ιMulti hu, lineDerivOp_apply]

/-- **Weak exterior differentiation by duality.** For locally integrable `u` and `w`, the
weak exterior derivative of `u` is `w` exactly when testing `w` against any test form gives
the same integral as testing `u` against its codifferential. -/
theorem _root_.Orientation.hasWeakExtDerivOn_iff_integral_inner_codifferential
    (hkl : k + 1 + l = finrank ℝ V)
    (hu : LocallyIntegrableOn u Ω μ) (hw : LocallyIntegrableOn w Ω μ) :
    HasWeakExtDerivOn μ Ω u w ↔ ∀ ψ : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      ∫ x, ⟪toCovector (ψ x), w x⟫ ∂μ =
        ∫ x, ⟪toCovector (o.testCodifferentialCLM hkl ψ x), u x⟫ ∂μ := by
  simp_rw [← testPairing_apply hw, ← testPairing_apply hu]
  constructor
  · intro h ψ
    let b := ((finBasis ℝ V).exteriorPower (k + 1)).map (alternatingFormEquiv V (k + 1))
    rw [← sum_postcompCLM_toSpanSingleton_coord b ψ, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [b, Basis.map_apply, basis_apply, ιMulti_family, testPairing_ιMulti hw,
      testPairing_testCodifferentialCLM_ιMulti o hkl hu, h.integral_testFunction]
  · intro h
    refine hasWeakExtDerivOn_iff_testFunction.mpr ⟨hu, hw, fun φ v ↦ ?_⟩
    rw [← testPairing_ιMulti hw, h, testPairing_testCodifferentialCLM_ιMulti o hkl hu]

/-- Integration by parts for a weak exterior derivative and a smooth compactly supported
test form. No weak derivatives of the individual coefficients of `u` are required. -/
theorem HasWeakExtDerivOn.integral_inner_codifferential (h : HasWeakExtDerivOn μ Ω u w)
    (o : Orientation ℝ V (Fin n)) (hkl : k + 1 + l = finrank ℝ V)
    (ψ : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    ∫ x, ⟪toCovector (ψ x), w x⟫ ∂μ =
      ∫ x, ⟪toCovector (o.testCodifferentialCLM hkl ψ x), u x⟫ ∂μ :=
  (o.hasWeakExtDerivOn_iff_integral_inner_codifferential hkl h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv).mp h ψ

/-- **Weak codifferentiation by duality.** The equation `δw = u`, expressed as
`d(⋆w) = (-1) ^ (k + 1) ⋆u` in the weak sense, holds exactly when `w` pairs with the
exterior derivative of every test form as `u` does with the test form itself. For `L²`
forms this is the adjoint identity for `d` on test forms. -/
theorem _root_.Orientation.hasWeakExtDerivOn_covectorHodgeStar_iff_integral_inner_extDeriv
    (hkl : k + 1 + l = finrank ℝ V) (hw : LocallyIntegrableOn w Ω μ)
    (hu : LocallyIntegrableOn u Ω μ) :
    HasWeakExtDerivOn μ Ω (fun x ↦ o.covectorHodgeStar hkl (w x))
      (fun x ↦ (-1 : ℝ) ^ (k + 1) • o.covectorHodgeStar (k := k) (l := l + 1) (by omega) (u x)) ↔
      ∀ φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ),
        ∫ x, ⟪toCovector (extDerivCLM φ x), w x⟫ ∂μ = ∫ x, ⟪toCovector (φ x), u x⟫ ∂μ := by
  have hkl' : k + (l + 1) = finrank ℝ V := by omega
  have hlk : l + 1 + k = finrank ℝ V := by omega
  rw [o.hasWeakExtDerivOn_iff_integral_inner_codifferential hlk]
  case hu =>
    exact (o.covectorHodgeStar hkl).toContinuousLinearEquiv.toContinuousLinearMap
      |>.locallyIntegrableOn_comp hw
  case hw =>
    exact ((o.covectorHodgeStar hkl').toContinuousLinearEquiv.toContinuousLinearMap
      |>.locallyIntegrableOn_comp hu).smul ((-1 : ℝ) ^ (k + 1))
  -- Write the arbitrary test in complementary degree as the star of a test in degree k.
  let e := postcompCLE (Ω := Ω) (n := ⊤) (o.formHodgeStar hkl').toContinuousLinearEquiv
  rw [e.surjective.forall]
  refine forall_congr' fun φ ↦ ?_
  have he : ⇑(e φ) = fun x ↦ o.formHodgeStar hkl' (φ x) := by
    funext x
    simp only [e, postcompCLE_apply, LinearEquiv.coe_toContinuousLinearEquiv']
  have hsign : (-1 : ℝ) ^ (n * (l + 2) + 1 + k * (l + 1)) = (-1 : ℝ) ^ (k + 1) := by
    have hn : n = k + 1 + l := (Fact.out : finrank ℝ V = n).symm.trans hkl.symm
    rw [hn]
    refine neg_one_pow_congr ?_
    simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
    tauto
  simp only [o.testCodifferentialCLM_apply, he, o.codifferential_formHodgeStar hlk hkl' hkl,
    hsign, toCovector_smul, ← o.covectorHodgeStar_toCovector, real_inner_smul_left,
    real_inner_smul_right, LinearIsometryEquiv.inner_map_map, extDerivCLM_apply,
    integral_const_mul]
  rw [mul_right_inj' (by simp), eq_comm]

/-- A weak exterior derivative can be tested against complementary forms using the wedge
product. Evaluating both top forms on the same basis makes the identity independent of
orientation and normalization. This extends the smooth integration by parts formula
`Module.Basis.integral_extDeriv_wedge_eq_integral_wedge_extDeriv`. -/
theorem _root_.Module.Basis.hasWeakExtDerivOn_iff_integral_wedge {m : ℕ}
    (b : Basis (Fin m) ℝ V) (hkl : k + 1 + l = m)
    (hu : LocallyIntegrableOn u Ω μ) (hw : LocallyIntegrableOn w Ω μ) :
    HasWeakExtDerivOn μ Ω u w ↔ ∀ φ : 𝓓(Ω, V [⋀^Fin l]→L[ℝ] ℝ),
      ∫ x, (w x).ofCovector.wedge (φ x) (b ∘ Fin.cast hkl) ∂μ =
        (-1 : ℝ) ^ (k + 1) * ∫ x, (u x).ofCovector.wedge (extDeriv φ x)
          (b ∘ Fin.cast (by omega)) ∂μ := by
  have hn : finrank ℝ V = m := by simp [finrank_eq_card_basis b]
  let : Fact (finrank ℝ V = m) := ⟨hn⟩
  let o := b.orientation
  have hvol : o.volumeForm b ≠ 0 := Orientation.volumeForm_apply_ne_zero_iff.mpr b.linearIndependent
  have hcomp (r : ℕ) (h₁ : r = m) (h₂ : m = r) :
      (⇑b ∘ Fin.cast h₁) ∘ finCongr h₂ = b := by ext i; simp
  have hd : k + 1 + l = finrank ℝ V := hkl.trans hn.symm
  have hd' : k + (l + 1) = finrank ℝ V := by omega
  let e := postcompCLE (Ω := Ω) (n := ⊤) (o.formHodgeStar hd).toContinuousLinearEquiv
  rw [o.hasWeakExtDerivOn_iff_integral_inner_codifferential hd hu hw, e.surjective.forall]
  refine forall_congr' fun ψ ↦ ?_
  have he : ⇑(e ψ) = fun x ↦ o.formHodgeStar hd (ψ x) := by
    funext x
    simp only [e, postcompCLE_apply, LinearEquiv.coe_toContinuousLinearEquiv']
  -- Convert both Gram pairings to top forms, as in
  -- Orientation.integral_alternatingFormInner_extDeriv_eq_codifferential.
  have hstar {i j : ℕ} (hij : i + j = finrank ℝ V) (α : Covector V i)
      (β : V [⋀^Fin i]→L[ℝ] ℝ) :
      ⟪toCovector β, α⟫ * o.volumeForm b =
        α.ofCovector.wedge (o.formHodgeStar hij β) (b ∘ Fin.cast (hij.trans hn)) := by
    rw [real_inner_comm, inner_eq_alternatingFormInner, ofCovector_toCovector,
      o.wedge_formHodgeStar_apply, hcomp]
  rw [← mul_left_inj' hvol, ← integral_mul_const, ← integral_mul_const]
  simp only [o.testCodifferentialCLM_apply, he, hstar hd, hstar hd',
    o.formHodgeStar_codifferential hd hd', ContinuousAlternatingMap.wedge_smul_right,
    smul_apply, smul_eq_mul, integral_const_mul]

end TauCeti
