/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Hilbert.Domain
public import TauCeti.Analysis.Complex.UpperHalfPlane.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Holomorphy on Hilbert upper half-space

`IsHolomorphic` means complex differentiability of the coordinatewise `ofComplex` extension on
the open polyhalf-plane. It agrees with differentiability on the product complex manifold.
The predicate is closed under pointwise algebra operations and invariant under precomposition
by the positive-determinant matrix action.

The trace pairing and its Fourier exponential use the real embeddings indexed by infinite
places. These exponentials are holomorphic for every exponent, including mixed-sign exponents;
positivity of Fourier support is a separate arithmetic property.
-/

public section

open NumberField
open scoped UpperHalfPlane Manifold

namespace TauCeti.HilbertModularForm

variable {F : Type*} [Field F]

/-- A function on Hilbert upper half-space is holomorphic if its coordinatewise `ofComplex`
extension is complex differentiable on the open polyhalf-plane. -/
def IsHolomorphic (f : UpperHalfSpace F → ℂ) : Prop :=
  DifferentiableOn ℂ (fun z : InfinitePlace F → ℂ ↦ f (fun w ↦ UpperHalfPlane.ofComplex (z w)))
    {z | ∀ w, 0 < (z w).im}

/-- The defining complex differentiability condition for holomorphy. -/
theorem isHolomorphic_def (f : UpperHalfSpace F → ℂ) :
    IsHolomorphic f ↔
      DifferentiableOn ℂ
        (fun z : InfinitePlace F → ℂ ↦ f (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        {z | ∀ w, 0 < (z w).im} := (Iff.rfl)

/-- Analytic holomorphy agrees with holomorphy in the product complex manifold structure. -/
theorem isHolomorphic_iff_mdifferentiable [Fintype (InfinitePlace F)] {f : UpperHalfSpace F → ℂ} :
    IsHolomorphic f ↔
      MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ) f :=
  UpperHalfPlane.mdifferentiable_pi_iff_differentiableOn.symm

/-- Constant functions are holomorphic. -/
@[simp]
theorem isHolomorphic_const (c : ℂ) : IsHolomorphic (fun _ : UpperHalfSpace F ↦ c) :=
  differentiableOn_const c

/-- The zero function is holomorphic. -/
@[simp]
theorem isHolomorphic_zero : IsHolomorphic (0 : UpperHalfSpace F → ℂ) := by
  simpa only [Pi.zero_def] using isHolomorphic_const (F := F) 0

/-- The constant one function is holomorphic. -/
@[simp]
theorem isHolomorphic_one : IsHolomorphic (1 : UpperHalfSpace F → ℂ) := by
  simpa only [Pi.one_def] using isHolomorphic_const (F := F) 1

section Holomorphy

variable [Finite (InfinitePlace F)]

/-- A holomorphic function on Hilbert upper half-space is continuous. -/
theorem IsHolomorphic.continuous {f : UpperHalfSpace F → ℂ} (hf : IsHolomorphic f) :
    Continuous f := by
  let := Fintype.ofFinite (InfinitePlace F)
  exact (isHolomorphic_iff_mdifferentiable.mp hf).continuous

/-- Sums of holomorphic functions are holomorphic. -/
theorem IsHolomorphic.add {f g : UpperHalfSpace F → ℂ}
    (hf : IsHolomorphic f) (hg : IsHolomorphic g) : IsHolomorphic (f + g) := by
  let := Fintype.ofFinite (InfinitePlace F)
  rw [isHolomorphic_def] at *
  simpa only [Pi.add_def] using DifferentiableOn.add hf hg

/-- Products of holomorphic functions are holomorphic. -/
theorem IsHolomorphic.mul {f g : UpperHalfSpace F → ℂ}
    (hf : IsHolomorphic f) (hg : IsHolomorphic g) : IsHolomorphic (f * g) := by
  let := Fintype.ofFinite (InfinitePlace F)
  rw [isHolomorphic_def] at *
  simpa only [Pi.mul_def] using DifferentiableOn.mul hf hg

/-- Negatives of holomorphic functions are holomorphic. -/
theorem IsHolomorphic.neg {f : UpperHalfSpace F → ℂ} (hf : IsHolomorphic f) :
    IsHolomorphic (-f) := by
  let := Fintype.ofFinite (InfinitePlace F)
  rw [isHolomorphic_def] at *
  simpa only [Pi.neg_def] using DifferentiableOn.neg hf

/-- Differences of holomorphic functions are holomorphic. -/
theorem IsHolomorphic.sub {f g : UpperHalfSpace F → ℂ}
    (hf : IsHolomorphic f) (hg : IsHolomorphic g) : IsHolomorphic (f - g) := by
  let := Fintype.ofFinite (InfinitePlace F)
  rw [isHolomorphic_def] at *
  simpa only [Pi.sub_def] using DifferentiableOn.sub hf hg

/-- Complex scalar multiples of holomorphic functions are holomorphic. -/
theorem IsHolomorphic.const_smul {f : UpperHalfSpace F → ℂ} (hf : IsHolomorphic f) (c : ℂ) :
    IsHolomorphic (c • f) := by
  let := Fintype.ofFinite (InfinitePlace F)
  rw [isHolomorphic_def] at *
  simpa only [Pi.smul_def] using DifferentiableOn.const_smul hf c

/-- A finite sum of holomorphic functions is holomorphic. -/
theorem isHolomorphic_sum {ι : Type*} (s : Finset ι) {f : ι → UpperHalfSpace F → ℂ}
    (hf : ∀ i ∈ s, IsHolomorphic (f i)) : IsHolomorphic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isHolomorphic_zero (F := F)
  | @insert i s hi hs =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (hs fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- A finite product of holomorphic functions is holomorphic. -/
theorem isHolomorphic_prod {ι : Type*} (s : Finset ι) {f : ι → UpperHalfSpace F → ℂ}
    (hf : ∀ i ∈ s, IsHolomorphic (f i)) : IsHolomorphic (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using isHolomorphic_one (F := F)
  | @insert i s hi hs =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (hs fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

variable [IsTotallyReal F]

/-- Precomposition by a positive-determinant matrix preserves holomorphy. -/
theorem IsHolomorphic.comp_smul {f : UpperHalfSpace F → ℂ} (hf : IsHolomorphic f)
    (g : gl2Pos F) : IsHolomorphic (fun z ↦ f (g • z)) := by
  let := Fintype.ofFinite (InfinitePlace F)
  rw [isHolomorphic_iff_mdifferentiable] at *
  exact hf.comp (mdifferentiable_const_smul g)

/-- The positive-determinant action preserves and reflects holomorphy. -/
@[simp]
theorem isHolomorphic_comp_smul_iff {f : UpperHalfSpace F → ℂ} (g : gl2Pos F) :
    IsHolomorphic (fun z ↦ f (g • z)) ↔ IsHolomorphic f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp_smul g⟩
  simpa only [smul_inv_smul] using hf.comp_smul g⁻¹

end Holomorphy

variable [Fintype (InfinitePlace F)] [IsTotallyReal F]

/-- The complex trace pairing of a field element with the Hilbert upper half-space. -/
noncomputable def tracePairing (μ : F) (z : UpperHalfSpace F) : ℂ :=
  ∑ w, (w.realEmbedding μ : ℂ) * (z w : ℂ)

/-- The Fourier exponential with exponent `μ`, with the positive `2πi` convention. -/
noncomputable def expTrace (μ : F) (z : UpperHalfSpace F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * tracePairing μ z)

/-- The trace pairing is given by the sum over real embeddings. -/
theorem tracePairing_def (μ : F) (z : UpperHalfSpace F) :
    tracePairing μ z = ∑ w, (w.realEmbedding μ : ℂ) * (z w : ℂ) := (rfl)

/-- The Fourier exponential is the exponential of `2πi` times the trace pairing. -/
theorem expTrace_def (μ : F) (z : UpperHalfSpace F) :
    expTrace μ z = Complex.exp (2 * Real.pi * Complex.I * tracePairing μ z) := (rfl)

/-- The trace pairing is additive in its field argument. -/
@[simp]
theorem tracePairing_add (μ ν : F) (z : UpperHalfSpace F) :
    tracePairing (μ + ν) z = tracePairing μ z + tracePairing ν z := by
  simp [tracePairing_def, add_mul, Finset.sum_add_distrib]

/-- The zero exponent has zero trace pairing. -/
@[simp]
theorem tracePairing_zero (z : UpperHalfSpace F) : tracePairing (0 : F) z = 0 := by
  simp [tracePairing_def]

/-- Adding Fourier exponents multiplies their exponentials. -/
@[simp]
theorem expTrace_add (μ ν : F) (z : UpperHalfSpace F) :
    expTrace (μ + ν) z = expTrace μ z * expTrace ν z := by
  simp [expTrace_def, mul_add, Complex.exp_add]

/-- The zero Fourier exponential is the constant one. -/
@[simp]
theorem expTrace_zero (z : UpperHalfSpace F) : expTrace (0 : F) z = 1 := by
  simp [expTrace_def]

/-- The trace pairing is holomorphic in the upper half-space variable. -/
theorem isHolomorphic_tracePairing (μ : F) : IsHolomorphic (tracePairing μ) := by
  rw [isHolomorphic_iff_mdifferentiable]
  have h (w : InfinitePlace F) :
      MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ)
        (fun z : UpperHalfSpace F ↦ (w.realEmbedding μ : ℂ) * (z w : ℂ)) :=
    mdifferentiable_const.mul
      (UpperHalfPlane.mdifferentiable_coe.comp (mdifferentiable_apply (i := w)))
  have heq : tracePairing μ =
      ∑ w, fun z : UpperHalfSpace F ↦ (w.realEmbedding μ : ℂ) * (z w : ℂ) := by
    funext z
    rw [tracePairing_def, Finset.sum_apply]
  rw [heq]
  exact MDifferentiable.sum fun w _ ↦ h w

/-- Every Fourier exponential is holomorphic, with no sign condition on its exponent. -/
theorem isHolomorphic_expTrace (μ : F) : IsHolomorphic (expTrace μ) := by
  rw [isHolomorphic_iff_mdifferentiable]
  have ht := isHolomorphic_iff_mdifferentiable.mp (isHolomorphic_tracePairing μ)
  exact Complex.differentiable_exp.comp_mdifferentiable (mdifferentiable_const.mul ht)

end TauCeti.HilbertModularForm
