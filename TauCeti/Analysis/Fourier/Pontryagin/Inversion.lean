/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Absolute Fourier inversion on compact abelian groups

An integrable function with absolutely summable coefficients on a separating subgroup of
characters has a continuous representative given by its Fourier series. The argument uses
character orthogonality and Stone–Weierstrass, as in Rudin, *Fourier Analysis on Groups*, §1.2.
-/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction Pointwise

namespace PontryaginDual

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A circle-valued character viewed as a bounded complex-valued function. -/
noncomputable def toComplex (χ : PontryaginDual G) : G →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (χ x : ℂ))
    (continuous_subtypeVal.comp χ.continuous) 1 (fun x ↦ by simp)

/-- The complex-valued function of a character evaluates to its coerced circle value. -/
@[simp] theorem toComplex_apply (χ : PontryaginDual G) (x : G) :
    χ.toComplex x = (χ x : ℂ) := (rfl)

/-- The trivial character gives the constant function one. -/
@[simp] theorem toComplex_one : (1 : PontryaginDual G).toComplex = 1 := by
  ext x
  simp

/-- Multiplication of characters is pointwise multiplication of their complex values. -/
@[simp] theorem toComplex_mul (χ ψ : PontryaginDual G) :
    (χ * ψ).toComplex = χ.toComplex * ψ.toComplex := by
  ext x
  simp only [toComplex_apply, mul_apply]
  exact (Circle.coe_mul (χ x) (ψ x))

/-- Inverting a character conjugates its complex values. -/
@[simp] theorem toComplex_inv (χ : PontryaginDual G) : χ⁻¹.toComplex = star χ.toComplex := by
  ext x
  simp only [toComplex_apply, BoundedContinuousFunction.star_apply]
  exact Circle.coe_inv_eq_conj (χ x)

/-- A circle-valued character has supremum norm at most one. -/
@[simp] theorem norm_toComplex_le (χ : PontryaginDual G) : ‖χ.toComplex‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le (zero_le_one : (0 : ℝ) ≤ 1)).2 fun x ↦ by simp

/-- The bounded complex-valued functions of a subgroup of characters span a dense subspace
if the characters separate points of a compact Hausdorff group. -/
theorem dense_span_toComplex [CompactSpace G] [T2Space G] (D : Subgroup (PontryaginDual G))
    (hsep : ∀ x y : G, x ≠ y → ∃ χ : D, χ.val x ≠ χ.val y) :
    Dense (Submodule.span ℂ (range fun χ : D ↦ χ.val.toComplex) : Set (G →ᵇ ℂ)) := by
  let φ : D →* C(G, ℂ) :=
    { toFun := fun χ ↦ χ.val.toComplex.toContinuousMap
      map_one' := by ext x; simp
      map_mul' := by intro a b; ext x; simp [Subgroup.coe_mul] }
  let S : Set C(G, ℂ) := range φ
  have hstar : star S ⊆ S := by
    intro g hg
    obtain ⟨a, ha⟩ := Set.mem_star.mp hg
    refine ⟨a⁻¹, ?_⟩
    have hφ (a : D) : φ a⁻¹ = star (φ a) := by
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_inv, toComplex_inv]
      rfl
    rw [hφ, ha, star_star]
  have hspan : (StarAlgebra.adjoin ℂ S).toSubalgebra.toSubmodule = Submodule.span ℂ S := by
    rw [StarAlgebra.adjoin_eq_span, union_eq_left.mpr hstar]
    have hS : S = (MonoidHom.mrange φ : Set C(G, ℂ)) := rfl
    rw [hS, Submonoid.closure_eq]
  have hS : (StarAlgebra.adjoin ℂ S).SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := hsep x y hxy
    refine ⟨φ a, ⟨φ a, StarAlgebra.mem_adjoin_of_mem ℂ (Set.mem_range_self a), rfl⟩, ?_⟩
    exact Subtype.coe_injective.ne ha
  have hdense : Dense (Submodule.span ℂ S : Set C(G, ℂ)) := by
    rw [← hspan, dense_iff_closure_eq, Subalgebra.coe_toSubmodule,
      StarSubalgebra.coe_toSubalgebra, ← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hS,
      StarSubalgebra.coe_top]
  let e := ContinuousMap.linearIsometryBoundedOfCompact G ℂ ℂ
  have himage : e '' (Submodule.span ℂ S : Set C(G, ℂ)) =
      (Submodule.span ℂ (range fun χ : D ↦ χ.val.toComplex) : Set (G →ᵇ ℂ)) := by
    have he : (e : C(G, ℂ) → (G →ᵇ ℂ)) = e.toLinearEquiv.toLinearMap := rfl
    rw [he, ← Submodule.map_coe, Submodule.map_span, ← range_comp]
    rfl
  rw [← himage]
  exact e.surjective.denseRange.dense_of_mapsTo e.continuous hdense (mapsTo_image _ _)

variable [MeasurableSpace G] {μ : Measure G}

/-- The integral of a nontrivial circle-valued character against a left invariant measure is
zero, with the usual Bochner convention when the character is not integrable. -/
theorem integral_toComplex_eq_zero [MeasurableMul G] [μ.IsMulLeftInvariant]
    {χ : PontryaginDual G} (hχ : χ ≠ 1) : ∫ x, χ.toComplex x ∂μ = 0 := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
  have he := integral_mul_left_eq_self (μ := μ) (fun x ↦ χ.toComplex x) g
  have hmul (x : G) : (χ (g * x) : ℂ) = (χ g : ℂ) * (χ x : ℂ) := by simp
  simp only [toComplex_apply, hmul, integral_const_mul] at he
  have hg' : (χ g : ℂ) ≠ 1 := by simpa using Subtype.coe_injective.ne hg
  exact (mul_eq_zero.mp (by linear_combination he :
    ((χ g : ℂ) - 1) * (∫ x, (χ x : ℂ) ∂μ) = 0)).resolve_left (sub_ne_zero.mpr hg')

/-- The characters are orthonormal for an invariant probability measure. -/
theorem integral_mul_star_toComplex [MeasurableMul G] [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure μ] (χ ψ : PontryaginDual G) [Decidable (χ = ψ)] :
    (∫ x, χ.toComplex x * star (ψ.toComplex x) ∂μ) = if χ = ψ then 1 else 0 := by
  have he (x : G) : χ.toComplex x * star (ψ.toComplex x) = (χ * ψ⁻¹).toComplex x := by
    simp only [toComplex_mul, toComplex_inv, mul_apply, BoundedContinuousFunction.star_apply]
  simp only [he]
  split_ifs with h
  · simp [h]
  · exact integral_toComplex_eq_zero (by simpa [mul_inv_eq_one] using h)

/-- On a compact Hausdorff group, vanishing integrals against a separating subgroup of
characters force an integrable function to vanish almost everywhere. -/
theorem ae_eq_zero_of_integral_mul_toComplex_eq_zero [BorelSpace G] [CompactSpace G] [T2Space G]
    [μ.Regular] (D : Subgroup (PontryaginDual G))
    (hsep : ∀ x y : G, x ≠ y → ∃ χ : D, χ.val x ≠ χ.val y)
    {f : G → ℂ} (hf : Integrable f μ)
    (h : ∀ χ : D, ∫ x, f x * χ.val.toComplex x ∂μ = 0) : f =ᵐ[μ] 0 := by
  let Z : Submodule ℂ (G →ᵇ ℂ) :=
    { carrier := {g | ∫ x, f x * g x ∂μ = 0}
      zero_mem' := by simp
      add_mem' := by
        intro g k hg hk
        simp only [mem_ofPred_eq] at hg hk ⊢
        simp only [add_apply, mul_add]
        have hi (v : G →ᵇ ℂ) : Integrable (fun x ↦ f x * v x) μ := v.integrable_smul hf
        rw [integral_add (hi g) (hi k), hg, hk, add_zero]
      smul_mem' := by
        intro a g hg
        simp only [mem_ofPred_eq] at hg ⊢
        simp [mul_left_comm _ a, integral_const_mul, hg] }
  have hZ : IsClosed (Z : Set (G →ᵇ ℂ)) :=
    isClosed_eq hf.continuous_integral_smul continuous_const
  have hmem : Submodule.span ℂ (range fun χ : D ↦ χ.val.toComplex) ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨χ, rfl⟩
    exact h χ
  apply hf.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
  intro g hg _
  let g' := ContinuousMap.equivBoundedOfCompact G ℂ
    ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp hg⟩
  have hzero : g' ∈ Z :=
    closure_minimal hmem hZ ((dense_span_toComplex D hsep).closure_eq ▸ mem_univ g')
  have he : ∫ x, f x * g' x ∂μ = 0 := hzero
  simpa [g', Complex.real_smul, mul_comm, ContinuousMap.equivBoundedOfCompact] using he

/-- Absolute Fourier inversion for an integrable function on a compact Hausdorff group. It
suffices to use a subgroup of characters separating points; no enumeration of the full dual is
required. The series gives equality almost everywhere, not a pointwise identity for arbitrary
integrable representatives. -/
theorem exists_ae_eq_of_summable_fourier [BorelSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [μ.Regular] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (D : Subgroup (PontryaginDual G))
    (hsep : ∀ x y : G, x ≠ y → ∃ χ : D, χ.val x ≠ χ.val y)
    {f : G → ℂ} (hf : Integrable f μ)
    (hs : Summable fun χ : D ↦ ‖∫ x, f x * star (χ.val.toComplex x) ∂μ‖) :
    ∃ F : G →ᵇ ℂ, f =ᵐ[μ] F ∧
      ‖F‖ ≤ ∑' χ : D, ‖∫ x, f x * star (χ.val.toComplex x) ∂μ‖ := by
  classical
  let c (χ : D) := ∫ x, f x * star (χ.val.toComplex x) ∂μ
  let F : G →ᵇ ℂ := ∑' χ : D, c χ • χ.val.toComplex
  have hle (χ : D) : ‖c χ • χ.val.toComplex‖ ≤ ‖c χ‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) χ.val.norm_toComplex_le
  have hnorm := hs.of_nonneg_of_le (fun χ ↦ norm_nonneg (c χ • χ.val.toComplex)) hle
  have hsum := hnorm.of_norm
  have hF : Integrable F μ := F.integrable (μ := μ)
  have hcoeff (χ : D) : (∫ x, F x * star (χ.val.toComplex x) ∂μ) = c χ := by
    let L : (G →ᵇ ℂ) →L[ℝ] ℂ := BoundedContinuousFunction.integralSMulCLM
      ((star χ.val.toComplex).integrable (μ := μ))
    have hL (g : G →ᵇ ℂ) : L g = ∫ x, g x * star (χ.val.toComplex x) ∂μ := by
      simp [L, smul_eq_mul, mul_comm]
    rw [← hL, ← (hsum.hasSum.mapL L).tsum_eq]
    simp only [hL, smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, integral_mul_star_toComplex]
    simp
  have hAE : (fun x ↦ f x - F x) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_mul_toComplex_eq_zero D hsep (hf.sub hF) fun χ ↦ ?_
    have hconj (x : G) : star ((χ⁻¹ : D).val.toComplex x) = χ.val.toComplex x := by
      rw [Subgroup.coe_inv, toComplex_inv, BoundedContinuousFunction.star_apply, star_star]
    have hc := hcoeff χ⁻¹
    dsimp only [c] at hc
    simp only [hconj] at hc
    have hi (u : G → ℂ) (hu : Integrable u μ) :
        Integrable (fun x ↦ u x * χ.val.toComplex x) μ := χ.val.toComplex.integrable_smul hu
    simp only [sub_mul]
    rw [integral_sub (hi f hf) (hi F hF), hc, sub_self]
  refine ⟨F, hAE.mono fun x hx ↦ sub_eq_zero.mp hx, ?_⟩
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hs)

end PontryaginDual
