/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Hermitian

/-!
# Periods of cyclotomic frame forms

On rational vectors the frame forms in complex place coordinates are scaled relative traces.
Consequently a frame vector in the Weil lattice takes the scaled Weil period lattice into
any module over the quadratic integers containing the chosen one-variable period.

The period calculation is the trace step in
`New.Parameters.exists_isResolutionProduct_of_isTightFrame`, in
`New/Derivatives/Vacuum/TightFrames.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`.
-/

public noncomputable section

open Algebra IsCyclotomicExtension NumberField NumberField.IsCMField
open scoped BigOperators ComplexConjugate nonZeroDivisors

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The sum over the chosen complex place representatives is the relative trace to the
quadratic base, evaluated in its fixed complex embedding. -/
theorem sum_hostEmbedding_eq_trace (x : P.hostField s) :
    ∑ τ : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s τ x =
      algebraMap P.baseField ℂ (trace P.baseField (P.hostField s) x) := by
  classical
  let e := (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm.toEquiv.trans
    (Normal.algHomEquivAut P.baseField ℂ (P.hostField s)).symm
  rw [trace_eq_sum_embeddings]
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  suffices h : P.hostEmbedding s τ = e τ from DFunLike.congr_fun h x
  have hz := P.isPrimitiveRoot_hostRoot s
  apply (hz.powerBasis P.baseField).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen, hostEmbedding_hostRoot]
  simp only [e, Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    Normal.algHomEquivAut_symm_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    IsScalarTower.coe_toAlgHom']
  rw [autEquivPow_apply_of_pow_eq_one (P.hostField s) (P.irreducible_cyclotomic_baseField s)
    ((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm τ) hz.pow_eq_one,
    MulEquiv.apply_symm_apply, map_pow]
  rfl

/-- In complex place coordinates, the linear form associated to a frame vector `w` in
coordinate `i` is the row with coefficients `b * conj (τ w)`. -/
def frameLinearForm {ι : Type*} (b : ℂ) (w : P.hostField s) (i : ι) :
    ((ZMod (P.q₁ s))ˣ × ι → ℂ) →L[ℂ] ℂ :=
  ∑ τ, (b * conj (P.hostEmbedding s τ w)) • ContinuousLinearMap.proj (R := ℂ) (τ, i)

/-- Evaluate the frame form by summing the contributions of the place coordinates. -/
@[simp] theorem frameLinearForm_apply {ι : Type*} (b : ℂ) (w : P.hostField s) (i : ι)
    (z : (ZMod (P.q₁ s))ˣ × ι → ℂ) :
    P.frameLinearForm s b w i z = ∑ τ, (b * conj (P.hostEmbedding s τ w)) * z (τ, i) := by
  simp [frameLinearForm]

/-- On the diagonal image of a rational vector scaled by `c`, the frame form is the relative
Hermitian trace in the selected coordinate, scaled by `b * c`. -/
theorem frameLinearForm_hostEmbedding {ι : Type*} (b c : ℂ) (w : P.hostField s) (i : ι)
    (x : ι → P.hostField s) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) =
      (b * c) * algebraMap P.baseField ℂ
        (trace P.baseField (P.hostField s) (x i * complexConj (P.hostField s) w)) := by
  rw [frameLinearForm_apply, ← sum_hostEmbedding_eq_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [map_mul]
  have hc : P.hostEmbedding s τ (complexConj (P.hostField s) w) =
      conj (P.hostEmbedding s τ w) :=
    complexEmbedding_complexConj (P.hostField s) (P.hostEmbedding s τ).toRingHom w
  rw [hc]
  ring

/-- A frame vector in the inverse fractional ideal of `I` takes the scaled period lattice
built from that ideal into `Λ` if `I` times its conjugate contains the relative different.
The scales of the form and the diagonal embedding combine to the one-variable period
`b * c ∈ Λ`. No tightness assumption is needed. -/
theorem frameLinearForm_hostEmbedding_mem {ι : Type*} {b c : ℂ} {Λ : Submodule (𝓞 P.baseField) ℂ}
    (hbc : b * c ∈ Λ) (I : Ideal (𝓞 (P.hostField s)))
    (hI : differentIdeal (𝓞 P.baseField) (𝓞 (P.hostField s)) ≤
      I * I.map (ringOfIntegersComplexConj (P.hostField s)).toRingHom)
    {w : P.hostField s} (hw : w ∈ (I : FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s))⁻¹)
    (i : ι) (x : ι → P.hostField s)
    (hx : x i ∈ (I : FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s))⁻¹) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) ∈ Λ := by
  obtain ⟨r, hr⟩ := I.trace_mul_complexConj_mem_of_differentIdeal_le hI hx hw
  rw [frameLinearForm_hostEmbedding, ← hr, ← IsScalarTower.algebraMap_apply, mul_comm,
    ← Algebra.smul_def]
  exact Λ.smul_mem r hbc

/-- Even away from the period lattice, the frame form sends rational translates to torsion
points of the one-variable lattice. This uses only that the combined scale `b * c` is a period. -/
theorem frameLinearForm_hostEmbedding_mem_torsionPoints {ι : Type*} {b c : ℂ}
    {Λ : Submodule (𝓞 P.baseField) ℂ} (hbc : b * c ∈ Λ) (w : P.hostField s) (i : ι)
    (x : ι → P.hostField s) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) ∈
      (Λ.restrictScalars ℤ).torsionPoints := by
  let t := trace P.baseField (P.hostField s) (x i * complexConj (P.hostField s) w)
  obtain ⟨n, hn, hnint⟩ := exists_integral_multiples ℤ ℚ ({t} : Finset P.baseField)
  let r : 𝓞 P.baseField := ⟨n • t, hnint t (Finset.mem_singleton_self t)⟩
  refine Submodule.mem_torsionPoints_iff.mpr ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, ?_⟩
  have hmem : n • ((b * c) * algebraMap P.baseField ℂ t) ∈ Λ := by
    convert Λ.smul_mem r hbc using 1
    rw [Algebra.smul_def (R := 𝓞 P.baseField),
      IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField ℂ]
    simp [r, zsmul_eq_mul, mul_left_comm, mul_comm, mul_assoc]
  rw [frameLinearForm_hostEmbedding, Submodule.restrictScalars_mem, ← natCast_zsmul,
    Int.natCast_natAbs]
  rcases le_total 0 n with h | h
  · simpa only [abs_of_nonneg h, t] using hmem
  · simpa only [abs_of_nonpos h, neg_zsmul, t] using Λ.neg_mem hmem

end TauCeti.OneSidedBound.Parameters
