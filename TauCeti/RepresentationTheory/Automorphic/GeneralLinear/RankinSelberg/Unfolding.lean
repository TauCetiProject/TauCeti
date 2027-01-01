/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Stages
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.WhittakerCoefficient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker

/-!
# Unfolding a sum over `N(K) \ GLₙ(K)` of values of a Whittaker function

Let `K` be a number field with adeles `𝔸`, let `N` be the group of upper-unitriangular matrices in
`GLₙ` and let `ψ` be a character of `𝔸` trivial on `K`. Let `W` be a Whittaker function for `ψ` on
`GLₙ(𝔸)` and let `φ` be a function on `GLₙ(𝔸)` left invariant under `GLₙ(K)`. The main result is

`∫_{GLₙ(K) \ GLₙ(𝔸)} (∑_γ W(γ g)) φ(g) dg = vol(N(K) \ N(𝔸)) ∫_{N(𝔸) \ GLₙ(𝔸)} W(g) W'_φ(g) dg`,

with `γ` in `N(K) \ GLₙ(K)` and `W'_φ` the Whittaker coefficient of `φ` for `ψ⁻¹`
(`TauCeti.GlobalNumberFields.whittakerCoefficient`). Both sides are the integral of `W φ` over
`N(K) \ GLₙ(𝔸)`: the left side collects the cosets of `N(K)` in one coset of `GLₙ(K)`, and the right
side integrates first over `N(K) \ N(𝔸)`, where `W(u g) = ψ_N(u) W(g)`.

This is the step that turns a global Rankin–Selberg integral, in which a cusp form is replaced by
its Fourier expansion, into an integral of Whittaker functions. The quotient measures are those of
`MeasureTheory.Measure.quotientMeasure`, for an s-finite left invariant measure on `GLₙ(𝔸)`, such as
a Haar measure, counting measure on `GLₙ(K)` and a Haar measure `ν` on `N(𝔸)`; the volume is that of
the fundamental domain `TauCeti.GlobalNumberFields.upperUnitriangularFundamentalDomain` for `ν`.

The absolute convergence of the right side is a hypothesis, as the finiteness of
`∫_{N(𝔸) \ GLₙ(𝔸)} |W(g)| ∫_{N(K) \ N(𝔸)} |φ(u g)| du dg`. When `φ` is bounded, as cusp forms with
unitary central character are, it follows from the convergence of `∫_{N(𝔸) \ GLₙ(𝔸)} |W(g)| dg`.

## Main results

* `TauCeti.GlobalNumberFields.integral_tsum_map_out_mul_of_isWhittakerFunction`: the unfolding.
* `TauCeti.GlobalNumberFields.integral_mul_absDet_cpow_eq_of_tsum_eq`: the unfolding with a factor
  `|det g| ^ s`, for a function that is the sum `∑_γ W(γ g)` wherever this sum converges absolutely.
* `TauCeti.GlobalNumberFields.ae_summable_norm_map_out_mul_of_isWhittakerFunction`: the sum over `γ`
  converges absolutely at almost every `g` with `φ(g) ≠ 0`.
* `TauCeti.GlobalNumberFields.lintegral_eNorm_mul_setLIntegral_ne_top`: the convergence hypothesis
  for bounded `φ`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 5.
-/

public section

open Matrix NumberField MeasureTheory MeasureTheory.Measure MulAction
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The chosen representatives of the cosets in `N(K) \ GLₙ(K)` represent the cosets of `N(K)` in
the image of `GLₙ(K)` in `GLₙ(𝔸)`. -/
private theorem existsUnique_mul_inv_out_mem
    (γ : (GeneralLinearGroup.map (n := Fin n) (algebraMap K 𝔸[K])).range) :
    ∃! q : UpperUnitriangularQuotient (Fin n) K,
      (γ * ((GeneralLinearGroup.map (algebraMap K 𝔸[K])).rangeRestrict q.out)⁻¹ :
        GL (Fin n) 𝔸[K]) ∈ (principalUpperUnitriangularSubgroup K (Fin n)).map
          (upperUnitriangularGroup (Fin n) 𝔸[K]).subtype := by
  obtain ⟨_, γ, rfl⟩ := γ
  have hinj : Function.Injective (GeneralLinearGroup.map (n := Fin n) (algebraMap K 𝔸[K])) :=
    GeneralLinearGroup.map_injective (algebraMap K 𝔸[K]).injective
  have key (q : UpperUnitriangularQuotient (Fin n) K) :
      (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ *
        ((GeneralLinearGroup.map (algebraMap K 𝔸[K])).rangeRestrict q.out)⁻¹ : GL (Fin n) 𝔸[K]) ∈
          (principalUpperUnitriangularSubgroup K (Fin n)).map
            (upperUnitriangularGroup (Fin n) 𝔸[K]).subtype ↔ q = Quotient.mk _ γ := by
    rw [mem_map_subtype_principalUpperUnitriangularSubgroup, eq_comm, ← q.out_eq,
      UpperUnitriangularQuotient.mk_eq_mk_iff, q.out_eq]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    rw [Subgroup.coe_inv, MonoidHom.coe_rangeRestrict, eq_mul_inv_iff_mul_eq, ← map_mul,
      hinj.eq_iff]
  exact ⟨_, (key _).2 rfl, fun q ↦ (key q).1⟩

variable (μ : Measure (GL (Fin (n + 1)) 𝔸[K])) [μ.IsMulLeftInvariant] [SFinite μ]
  (ν : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])) [ν.IsHaarMeasure]
  {ψ : AddChar 𝔸[K] Circle} {W φ : GL (Fin (n + 1)) 𝔸[K] → ℂ}

/-- The values of a Whittaker function at the points of `N(𝔸)`, in terms of `ψ_N`. -/
private theorem apply_coe_mul (hW : IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W)
    (u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) (g : GL (Fin (n + 1)) 𝔸[K]) :
    W (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * W g := by
  rw [isWhittakerFunction_iff.1 hW, UpperUnitriangularGroup.adjacentChar_apply,
    UpperUnitriangularGroup.adjacentChar_apply, MonoidHom.coe_compAddChar, Function.comp_apply]
  exact congrArg (· * _) (Circle.coeHom_apply _)

/-- The product of a Whittaker function for `ψ` and a left `N(K)`-invariant function is left
`N(K)`-invariant. -/
private theorem apply_mul_of_mem (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hW : IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (a : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])
    (ha : a ∈ principalUpperUnitriangularSubgroup K (Fin (n + 1))) (g : GL (Fin (n + 1)) 𝔸[K]) :
    (W * φ) (a * g) = (W * φ) g := by
  obtain ⟨γ, rfl⟩ := (mem_principalUpperUnitriangularSubgroup K).1 ha
  rw [Pi.mul_apply, Pi.mul_apply, apply_coe_mul hW, hφ,
    UpperUnitriangularGroup.adjacentChar_map_eq_one (a := 1) hK fun _ ↦ one_mem _,
    Circle.coe_one, one_mul]

/-- The absolute value of a Whittaker function is constant on the cosets of `N(𝔸)`. -/
private theorem setLIntegral_eNorm_mul (hW : IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W)
    (ν : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]))
    (s : Set (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])) (g : GL (Fin (n + 1)) 𝔸[K]) :
    ∫⁻ u in s, ‖(W * φ) (u * g)‖ₑ ∂ν = ‖W g‖ₑ * ∫⁻ u in s, ‖φ (u * g)‖ₑ ∂ν := by
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  simp [apply_coe_mul hW]

/-- The integral of `W φ` over `N(K) \ N(𝔸) g`, in terms of the Whittaker coefficient of `φ`. -/
private theorem setIntegral_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hW : IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    ∫ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)), (W * φ) (u * g) ∂ν =
      ν.real (upperUnitriangularFundamentalDomain K (Fin (n + 1))) *
        (W g * whittakerCoefficient ψ⁻¹ φ g) := by
  rw [whittakerCoefficient_eq_setAverage (by simpa [AddChar.map_neg_eq_inv] using hK) hφ ν
    (isFundamentalDomain_upperUnitriangularFundamentalDomain K ν), mul_left_comm,
    ← Complex.real_smul, measure_smul_setAverage _
      (measure_upperUnitriangularFundamentalDomain_ne_top K ν), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have h : (UpperUnitriangularGroup.adjacentChar ψ⁻¹ 1 u : ℂ)⁻¹ =
      UpperUnitriangularGroup.adjacentChar ψ 1 u := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← Circle.coe_mul, UpperUnitriangularGroup.adjacentChar_mul_adjacentChar_inv,
      Circle.coe_one]
  simp only [Pi.mul_apply, apply_coe_mul hW, h]
  ring

/-- **Absolute convergence of the unfolded sum.** Let `W` be a measurable Whittaker function for `ψ`
on `GLₙ(𝔸)`, and let `φ` be measurable and left invariant under `GLₙ(K)`. If
`∫_{N(𝔸) \ GLₙ(𝔸)} |W(g)| ∫_{N(K) \ N(𝔸)} |φ(u g)| du dg` is finite, then `∑_γ W(γ g)`, with `γ` in
`N(K) \ GLₙ(K)`, converges absolutely at almost every `g` with `φ(g) ≠ 0`. -/
theorem ae_summable_norm_map_out_mul_of_isWhittakerFunction
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hW : IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W) (hWm : Measurable W)
    (hφ : ∀ (γ : GL (Fin (n + 1)) K) g,
      φ (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) (hφm : Measurable φ)
    (hfin : ∫⁻ q, ‖W q.out‖ₑ * ∫⁻ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)),
      ‖φ (u * q.out)‖ₑ ∂ν ∂ν.quotientMeasure μ ≠ ∞) :
    ∀ᵐ q ∂(count : Measure (GeneralLinearGroup.map (n := Fin (n + 1))
        (algebraMap K 𝔸[K])).range).quotientMeasure μ, φ q.out ≠ 0 →
      Summable fun p : UpperUnitriangularQuotient (Fin (n + 1)) K ↦
        ‖W (GeneralLinearGroup.map (algebraMap K 𝔸[K]) p.out * q.out)‖ := by
  have hφN := (IsLeftMirabolicInvariant.of_forall hφ).upperUnitriangularGroupMap_mul
  refine (Subgroup.ae_summable_norm_quotientMeasure_count (μ := μ) (ν := ν)
    (map_subtype_principalUpperUnitriangularSubgroup_le_range K _) existsUnique_mul_inv_out_mem
    (isFundamentalDomain_upperUnitriangularFundamentalDomain K ν) (hWm.mul hφm).stronglyMeasurable
    (apply_mul_of_mem hK hW hφN) (by simpa only [setLIntegral_eNorm_mul hW] using hfin)).mono
      fun q hq hq0 ↦ ?_
  simpa [hφ, summable_mul_right_iff (norm_ne_zero_iff.2 hq0)] using hq

/-- **Unfolding a sum of values of a Whittaker function.** Let `ψ` be trivial on `K`, let `W` be a
measurable Whittaker function for `ψ` on `GLₙ(𝔸)`, and let `φ` be measurable and left invariant
under `GLₙ(K)`. Then
`∫_{GLₙ(K) \ GLₙ(𝔸)} (∑_γ W(γ g)) φ(g) dg = vol(N(K) \ N(𝔸)) ∫_{N(𝔸) \ GLₙ(𝔸)} W(g) W'_φ(g) dg`,
with `γ` in `N(K) \ GLₙ(K)` and `W'_φ` the Whittaker coefficient of `φ` for `ψ⁻¹`, if
`∫_{N(𝔸) \ GLₙ(𝔸)} |W(g)| ∫_{N(K) \ N(𝔸)} |φ(u g)| du dg` is finite. -/
theorem integral_tsum_map_out_mul_of_isWhittakerFunction (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hW : IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W) (hWm : Measurable W)
    (hφ : ∀ (γ : GL (Fin (n + 1)) K) g,
      φ (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) (hφm : Measurable φ)
    (hfin : ∫⁻ q, ‖W q.out‖ₑ * ∫⁻ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)),
      ‖φ (u * q.out)‖ₑ ∂ν ∂ν.quotientMeasure μ ≠ ∞) :
    ∫ q, (∑' p : UpperUnitriangularQuotient (Fin (n + 1)) K,
        W (GeneralLinearGroup.map (algebraMap K 𝔸[K]) p.out * q.out)) * φ q.out
        ∂(count : Measure (GeneralLinearGroup.map (n := Fin (n + 1))
          (algebraMap K 𝔸[K])).range).quotientMeasure μ =
      ν.real (upperUnitriangularFundamentalDomain K (Fin (n + 1))) *
        ∫ q, W q.out * whittakerCoefficient ψ⁻¹ φ q.out ∂ν.quotientMeasure μ := by
  have hφN := (IsLeftMirabolicInvariant.of_forall hφ).upperUnitriangularGroupMap_mul
  have h := Subgroup.integral_tsum_quotientMeasure_count_eq (μ := μ) (ν := ν)
    (map_subtype_principalUpperUnitriangularSubgroup_le_range K _) existsUnique_mul_inv_out_mem
    (isFundamentalDomain_upperUnitriangularFundamentalDomain K ν) (hWm.mul hφm).stronglyMeasurable
    (apply_mul_of_mem hK hW hφN) (by simpa only [setLIntegral_eNorm_mul hW] using hfin)
  simp only [setIntegral_mul ν hK hW hφN, integral_const_mul] at h
  simpa [hφ, tsum_mul_right] using h

/-- **Unfolding with a power of the determinant.** Let `ψ` be trivial on `K`, let `W` be a
measurable Whittaker function for `ψ` on `GLₙ(𝔸)`, and let `φ` be measurable and left invariant
under `GLₙ(K)`. Let `θ` be a function with `θ(g) = ∑_γ W(γ g)`, for `γ` in `N(K) \ GLₙ(K)`, at
every `g` at which this sum converges absolutely. Then
`∫_{GLₙ(K) \ GLₙ(𝔸)} θ(g) φ(g) |det g| ^ s dg
  = vol(N(K) \ N(𝔸)) ∫_{N(𝔸) \ GLₙ(𝔸)} W(g) W'_φ(g) |det g| ^ s dg`,
with `W'_φ` the Whittaker coefficient of `φ` for `ψ⁻¹`, if
`∫_{N(𝔸) \ GLₙ(𝔸)} |W(g) |det g| ^ s| ∫_{N(K) \ N(𝔸)} |φ(u g)| du dg` is finite. -/
theorem integral_mul_absDet_cpow_eq_of_tsum_eq (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hW : IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W) (hWm : Measurable W)
    (hφ : ∀ (γ : GL (Fin (n + 1)) K) g,
      φ (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) (hφm : Measurable φ)
    {θ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (hθ : ∀ g, (Summable fun p : UpperUnitriangularQuotient (Fin (n + 1)) K ↦
        W (GeneralLinearGroup.map (algebraMap K 𝔸[K]) p.out * g)) →
      ∑' p : UpperUnitriangularQuotient (Fin (n + 1)) K,
        W (GeneralLinearGroup.map (algebraMap K 𝔸[K]) p.out * g) = θ g) (s : ℂ)
    (hfin : ∫⁻ q, ‖W q.out * ((GeneralLinearGroup.absDet q.out : ℝ) : ℂ) ^ s‖ₑ *
      ∫⁻ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)), ‖φ (u * q.out)‖ₑ ∂ν
        ∂ν.quotientMeasure μ ≠ ∞) :
    ∫ q, θ q.out * φ q.out * ((GeneralLinearGroup.absDet q.out : ℝ) : ℂ) ^ s
        ∂(count : Measure (GeneralLinearGroup.map (n := Fin (n + 1))
          (algebraMap K 𝔸[K])).range).quotientMeasure μ =
      ν.real (upperUnitriangularFundamentalDomain K (Fin (n + 1))) *
        ∫ q, W q.out * whittakerCoefficient ψ⁻¹ φ q.out *
          ((GeneralLinearGroup.absDet q.out : ℝ) : ℂ) ^ s ∂ν.quotientMeasure μ := by
  have hWs := hW.mul_of_invariant
    (F := fun g ↦ ((GeneralLinearGroup.absDet g : ℝ) : ℂ) ^ s) fun u g ↦ by simp
  have hdet : Measurable fun g : GL (Fin (n + 1)) 𝔸[K] ↦
      ((GeneralLinearGroup.absDet g : ℝ) : ℂ) ^ s := by
    simpa only [GeneralLinearGroup.absDet_eq_ideleNorm_det] using
      (GeneralLinearGroup.continuous_ideleNorm_det_cpow s).measurable
  have hcomm (g : GL (Fin (n + 1)) 𝔸[K]) : W g * whittakerCoefficient ψ⁻¹ φ g *
      ((GeneralLinearGroup.absDet g : ℝ) : ℂ) ^ s =
        W g * ((GeneralLinearGroup.absDet g : ℝ) : ℂ) ^ s * whittakerCoefficient ψ⁻¹ φ g :=
    mul_right_comm ..
  simp only [hcomm]
  rw [← integral_tsum_map_out_mul_of_isWhittakerFunction μ ν hK hWs (hWm.mul hdet) hφ hφm hfin]
  refine integral_congr_ae ?_
  filter_upwards [ae_summable_norm_map_out_mul_of_isWhittakerFunction μ ν hK hWs (hWm.mul hdet) hφ
    hφm hfin] with q hq
  by_cases hq0 : φ q.out = 0
  · simp [hq0]
  have hsum := (hq hq0).of_norm
  simp only [map_mul GeneralLinearGroup.absDet, GeneralLinearGroup.absDet_map_algebraMap,
    one_mul] at hsum ⊢
  rw [summable_mul_right_iff
    (Complex.cpow_ne_zero_iff.2 (.inl (GeneralLinearGroup.coe_absDet_ne_zero _)))] at hsum
  rw [tsum_mul_right, hθ _ hsum]
  ring

omit [ν.IsHaarMeasure] in
/-- For bounded `φ`, the convergence hypothesis of
`integral_tsum_map_out_mul_of_isWhittakerFunction` follows from the absolute convergence of
`∫_{N(𝔸) \ GLₙ(𝔸)} W(g) dg`. -/
theorem lintegral_eNorm_mul_setLIntegral_ne_top [IsFiniteMeasureOnCompacts ν]
    {ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) 𝔸[K])} {C : ℝ} (hφ : ∀ g, ‖φ g‖ ≤ C)
    (hW : ∫⁻ q, ‖W q.out‖ₑ ∂ρ ≠ ∞) :
    ∫⁻ q, ‖W q.out‖ₑ * ∫⁻ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)),
      ‖φ (u * q.out)‖ₑ ∂ν ∂ρ ≠ ∞ := by
  have hle (g : GL (Fin (n + 1)) 𝔸[K]) :
      ∫⁻ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)), ‖φ (u * g)‖ₑ ∂ν ≤
        ENNReal.ofReal C * ν (upperUnitriangularFundamentalDomain K (Fin (n + 1))) := by
    rw [← setLIntegral_const]
    exact lintegral_mono fun u ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hφ _)
  have hC : ENNReal.ofReal C * ν (upperUnitriangularFundamentalDomain K (Fin (n + 1))) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_upperUnitriangularFundamentalDomain_ne_top K ν)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hW hC) ?_
  rw [← lintegral_mul_const' _ _ hC]
  exact lintegral_mono fun q ↦ mul_le_mul_right (hle _) _

end TauCeti.GlobalNumberFields
