/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.NumberTheory.NumberField.CMType.RealTensor
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
import TauCeti.Data.Matrix.DotProduct

/-!
# Polarized CM lattices

Let `E` be a CM algebra, a finite product of CM fields, with complex conjugation `x ↦ conj x`
given by the star operation, and let `Φ` be a CM type on `E`. For `ξ ∈ E` the **trace Riemann form**

  `E_ξ(x, y) = Tr_{E/ℚ}(ξ x conj y)`

is a rational bilinear form on `E` (`TauCeti.traceRiemannForm`). When `conj ξ = -ξ` it is
alternating. Through the type coordinates `ℝ ⊗[ℚ] E ≅ ℂ^Φ` of `TauCeti.CMType.realTensorEquiv`,
its real scalar extension is `E_ξ(u, v) = 2 ∑_{φ ∈ Φ} Re(φ(ξ) u_φ conj v_φ)`. For the complex
structure `J` of `Φ` (multiplication by `i` in every coordinate) this gives
`E_ξ(u, J u) = 2 ∑_{φ ∈ Φ} Im φ(ξ) |u_φ|²`. So `E_ξ(u, J u) > 0` for every `u ≠ 0` exactly when
`Im φ(ξ) > 0` for every `φ ∈ Φ`. This is the positivity condition of Milne's criterion for `E_ξ`
to be a Riemann form on the complex torus `ℂ^Φ / Φ(I)` attached to a lattice `I ⊆ E`.

**Polarized CM lattice data** of type `Φ` for a subring `O ⊆ E` consist of a full `ℤ`-lattice
`I ⊆ E` stable under `O`, and an element `ξ` with `conj ξ = -ξ`, `Im φ(ξ) > 0` for `φ ∈ Φ`, and
`E_ξ(I, I) ⊆ ℤ` (`TauCeti.CMType.PolarizedLattice`). The datum also records that the star
operation of `E` is complex conjugation at every complex embedding, `φ(conj x) = conj φ(x)`, which
is what makes `E_ξ` positive. Integrality says that `I` lies in its dual
lattice `I^# = {x | E_ξ(x, I) ⊆ ℤ}`, Mathlib's `LinearMap.BilinForm.dualSubmodule`. The datum is
*principal* when `I = I^#`. The units of `E` act on polarized CM lattice data by homotheties: `u`
carries `(I, ξ)` to `(u I, ξ / (u conj u))` without changing the form,
`E_{ξ / (u conj u)}(u x, u y) = E_ξ(x, y)` (`TauCeti.CMType.PolarizedLattice.lattice_smul`,
`TauCeti.CMType.PolarizedLattice.ξ_smul`). Polarized CM lattice data are considered up to
these homotheties, and they preserve principality.

## Main definitions

* `TauCeti.traceRiemannForm ξ`: the bilinear form `E_ξ(x, y) = Tr_{E/ℚ}(ξ x conj y)`.
* `TauCeti.CMType.PolarizedLattice Φ O`: polarized CM lattice data `(I, ξ)` of type `Φ` for `O`.
* `TauCeti.CMType.PolarizedLattice.IsPrincipallyPolarized`: the datum is principally polarized,
  `I = I^#`.
* The action `MulAction Eˣ (TauCeti.CMType.PolarizedLattice Φ O)` by the homotheties
  `u • (I, ξ) = (u I, ξ / (u conj u))`.

## Main results

* `TauCeti.traceRiemannForm_self`, `TauCeti.traceRiemannForm_swap`: `E_ξ` is alternating when
  `conj ξ = -ξ`.
* `TauCeti.traceRiemannForm_mul_mul`: `E_ξ(u x, u y) = E_{ξ u conj u}(x, y)`.
* `TauCeti.traceRiemannForm_mul_inv_mul_star_inv`: `E_{ξ / (u conj u)}(u x, u y) = E_ξ(x, y)`.
* `TauCeti.dualSubmodule_traceRiemannForm_units_smul`: the dual lattice of `u I` for
  `E_{ξ / (u conj u)}` is `u I^#`.
* `TauCeti.nondegenerate_traceRiemannForm`: `E_ξ` is nondegenerate for a unit `ξ` of an étale
  algebra.
* `TauCeti.CMType.algebraMap_trace_mul_star_dotProduct_mulVec`: the trace form of a matrix `A`
  over `E` in the coordinates of `Φ`, `Tr_{E/ℚ}(ξ zᴴ A y) = ∑_{φ ∈ Φ} 2 Re(φ(ξ) φ(z)ᴴ φ(A) φ(y))`
  for `y, z ∈ Eⁿ`.
* `TauCeti.CMType.baseChange_traceRiemannForm_apply`: the real scalar extension of `E_ξ` in the
  coordinates of `Φ`.
* `TauCeti.CMType.baseChange_traceRiemannForm_complexScalarHom_mul_mul`:
  `E_ξ(z u, z v) = |z|² E_ξ(u, v)` for the complex scalars defined by `Φ`.
* `TauCeti.CMType.forall_pos_baseChange_traceRiemannForm_iff`: `E_ξ(u, J u) > 0` for all `u ≠ 0`
  if and only if `Im φ(ξ) > 0` for all `φ ∈ Φ`.
* `TauCeti.CMType.PolarizedLattice.isPrincipallyPolarized_smul_iff`: homothety preserves
  principality.

## Conventions

The form is `E_ξ(x, y) = Tr(ξ x conj y)` with positivity `E_ξ(x, J x) > 0`. Streng uses
`Tr(ξ conj x y) = -E_ξ(x, y)` with the same `ξ`. The Riemann forms `E(i u, u) > 0` of
`ContinuousLinearMap.HasPositiveRiemannForm` have the opposite sign convention.

## References

* J. S. Milne, *Complex Multiplication*, §2, Example 2.9, pp.25–26, and Proposition 3.17, p.31.
* M. Streng, *An explicit version of Shimura's reciprocity law for Siegel modular functions*,
  §2.5.
-/

public section

open scoped Pointwise TensorProduct ComplexConjugate

namespace TauCeti

section Form

variable {E : Type*} [CommRing E] [StarRing E] [Algebra ℚ E]

/-- The **trace Riemann form** `E_ξ(x, y) = Tr_{E/ℚ}(ξ x conj y)` of an element `ξ` of a rational
algebra with conjugation. For a CM algebra `E` and a CM type `Φ`, its real scalar extension
satisfies `E_ξ(u, J u) > 0` for every nonzero `u`, where `J` is the complex structure of `Φ`,
exactly when `Im φ(ξ) > 0` for every `φ ∈ Φ`
(`TauCeti.CMType.forall_pos_baseChange_traceRiemannForm_iff`). -/
noncomputable def traceRiemannForm (ξ : E) : LinearMap.BilinForm ℚ E :=
  (Algebra.traceForm ℚ E).compl₁₂ (LinearMap.mulLeft ℚ ξ)
    (starRingAut (R := E)).toRatAlgEquiv.toLinearMap

@[simp]
theorem traceRiemannForm_apply (ξ x y : E) :
    traceRiemannForm ξ x y = Algebra.trace ℚ E (ξ * x * star y) := by
  simp [traceRiemannForm, Algebra.traceForm_apply, starRingAut_apply]

/-- **The trace Riemann form is alternating** when `conj ξ = -ξ`. -/
theorem traceRiemannForm_self {ξ : E} (hξ : star ξ = -ξ) (x : E) : traceRiemannForm ξ x x = 0 := by
  -- The trace is invariant under the conjugation of `E`.
  have h := Algebra.trace_eq_of_algEquiv (starRingAut : E ≃+* E).toRatAlgEquiv (ξ * x * star x)
  simp only [RingEquiv.coe_toRatAlgEquiv, starRingAut_apply] at h
  rw [star_mul', star_mul', star_star, hξ, show -ξ * star x * x = -(ξ * x * star x) by ring,
    map_neg] at h
  rw [traceRiemannForm_apply]
  linarith

/-- The trace Riemann form is antisymmetric when `conj ξ = -ξ`. -/
theorem traceRiemannForm_swap {ξ : E} (hξ : star ξ = -ξ) (x y : E) :
    traceRiemannForm ξ y x = -traceRiemannForm ξ x y :=
  (LinearMap.IsAlt.neg (B := traceRiemannForm ξ) (traceRiemannForm_self hξ) x y).symm

/-- **Homothety of the trace Riemann form**: `E_ξ(u x, u y) = E_{ξ u conj u}(x, y)`. In particular
`E_{ξ / (u conj u)}(u x, u y) = E_ξ(x, y)` for a unit `u`. -/
theorem traceRiemannForm_mul_mul (ξ u x y : E) :
    traceRiemannForm ξ (u * x) (u * y) = traceRiemannForm (ξ * u * star u) x y := by
  simp only [traceRiemannForm_apply, star_mul']
  congr 1
  ring

/-- A rational scalar factors out of the first argument of the trace Riemann form. -/
theorem traceRiemannForm_algebraMap_mul_left (ξ : E) (q : ℚ) (x y : E) :
    traceRiemannForm ξ (algebraMap ℚ E q * x) y = q * traceRiemannForm ξ x y := by
  rw [← Algebra.smul_def, LinearMap.map_smul₂, smul_eq_mul]

/-- A rational scalar factors out of the second argument of the trace Riemann form. -/
theorem traceRiemannForm_algebraMap_mul_right (ξ : E) (q : ℚ) (x y : E) :
    traceRiemannForm ξ x (algebraMap ℚ E q * y) = q * traceRiemannForm ξ x y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Algebra ℚ E] in
/-- The rescaled parameter `ξ / (u conj u)` of a homothety. -/
private theorem mul_inv_mul_star_inv_mul_mul_star (ξ : E) (u : Eˣ) :
    ξ * ↑u⁻¹ * star (↑u⁻¹ : E) * u * star (u : E) = ξ := by
  have h : star (↑u⁻¹ : E) * star (u : E) = 1 := by rw [← star_mul', Units.inv_mul, star_one]
  linear_combination (ξ * ↑u⁻¹ * u) * h + ξ * (u.inv_mul)

/-- **Homothety of the trace Riemann form** by a unit:
`E_{ξ / (u conj u)}(u x, u y) = E_ξ(x, y)`. -/
theorem traceRiemannForm_mul_inv_mul_star_inv (ξ : E) (u : Eˣ) (x y : E) :
    traceRiemannForm (ξ * ↑u⁻¹ * star (↑u⁻¹ : E)) (u * x) (u * y) = traceRiemannForm ξ x y := by
  rw [traceRiemannForm_mul_mul, mul_inv_mul_star_inv_mul_mul_star]

/-- The dual lattice of `u I` for `E_{ξ / (u conj u)}` is `u I^#`. -/
theorem dualSubmodule_traceRiemannForm_units_smul (ξ : E) (u : Eˣ) (I : Submodule ℤ E) :
    (traceRiemannForm (ξ * ↑u⁻¹ * star (↑u⁻¹ : E))).dualSubmodule (u • I) =
      u • (traceRiemannForm ξ).dualSubmodule I := by
  ext x
  rw [Submodule.mem_units_smul_iff_inv_mul_mem, LinearMap.BilinForm.mem_dualSubmodule,
    LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro h y hy
    have := h (u * y)
      (Submodule.mem_units_smul_iff_inv_mul_mem.mpr (by simpa [← mul_assoc] using hy))
    rwa [← traceRiemannForm_mul_inv_mul_star_inv ξ u, ← mul_assoc, Units.mul_inv, one_mul]
  · intro h y hy
    have := h _ (Submodule.mem_units_smul_iff_inv_mul_mem.mp hy)
    rwa [← traceRiemannForm_mul_inv_mul_star_inv ξ u, ← mul_assoc, ← mul_assoc, Units.mul_inv,
      one_mul, one_mul] at this

/-- **The trace Riemann form of a unit is nondegenerate** on an algebra whose trace form is
nondegenerate, such as an étale algebra over `ℚ`. -/
theorem nondegenerate_traceRiemannForm (hE : (Algebra.traceForm ℚ E).Nondegenerate) {ξ : E}
    (hξ : IsUnit ξ) : (traceRiemannForm ξ).Nondegenerate := by
  obtain ⟨u, rfl⟩ := hξ
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have : ↑u * x = 0 := hE.1 _ fun z ↦ by
      simpa [Algebra.traceForm_apply] using hx (star z)
    simpa using this
  · have : star y = 0 := hE.1 _ fun z ↦ by
      simpa [Algebra.traceForm_apply, ← mul_assoc, mul_comm z] using hy (↑u⁻¹ * z)
    simpa using this

end Form

namespace CMType

section RealForm

variable {E : Type*} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E] [StarRing E]

/-- **The trace Riemann form through a CM type**: if every complex embedding of `E` carries the
conjugation of `E` to complex conjugation, then `E_ξ(x, y) = 2 Re ∑_{φ ∈ Φ} φ(ξ) φ(x) conj φ(y)`. -/
theorem algebraMap_traceRiemannForm_apply (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ x y : E) :
    algebraMap ℚ ℝ (traceRiemannForm ξ x y) =
      2 * (∑ᶠ φ : Φ, φ.val ξ * φ.val x * conj (φ.val y)).re := by
  rw [traceRiemannForm_apply, algebraMap_trace_eq_two_mul_re_typeTrace Φ, typeTrace_apply,
    ← finsum_set_coe_eq_finsum_mem]
  simp only [map_mul, hstar, ← SetLike.coe_sort_coe]

open Matrix in
/-- **The trace form of a matrix through a CM type**: if every complex embedding of `E` carries the
conjugation of `E` to complex conjugation, then for `ξ ∈ E`, a matrix `A` over `E` and
`y, z ∈ Eⁿ`, `Tr_{E/ℚ}(ξ zᴴ A y) = ∑_{φ ∈ Φ} 2 Re(φ(ξ) φ(z)ᴴ φ(A) φ(y))`. -/
theorem algebraMap_trace_mul_star_dotProduct_mulVec {n : Type*} [Fintype n] (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) (A : Matrix n n E)
    (y z : n → E) :
    algebraMap ℚ ℝ (Algebra.trace ℚ E (ξ * (star z ⬝ᵥ A *ᵥ y))) =
      ∑ᶠ φ : Φ, 2 * ((φ : E →+* ℂ) ξ *
        (star (Φ.vecEmbedding z φ) ⬝ᵥ A.map φ *ᵥ Φ.vecEmbedding y φ)).re := by
  have := Fintype.ofFinite Φ
  rw [algebraMap_trace_eq_two_mul_re_typeTrace Φ, typeTrace_apply, ← finsum_set_coe_eq_finsum_mem]
  simp only [← SetLike.coe_sort_coe]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hy : Φ.vecEmbedding y φ = (φ : E →+* ℂ) ∘ y := funext (vecEmbedding_apply y φ)
  have hz : star (Φ.vecEmbedding z φ) = (φ : E →+* ℂ) ∘ star z := funext fun i ↦ by simp [hstar]
  rw [hy, hz, map_mul, RingHom.map_dotProduct_mulVec]

/-- **The real Riemann form in the coordinates of a CM type.** Under the type coordinates
`ℝ ⊗[ℚ] E ≅ ℂ^Φ`, the real scalar extension of `E_ξ` is
`E_ξ(u, v) = 2 Re ∑_{φ ∈ Φ} φ(ξ) u_φ conj v_φ`. -/
theorem baseChange_traceRiemannForm_apply (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) (u v : ℝ ⊗[ℚ] E) :
    (traceRiemannForm ξ).baseChange ℝ u v =
      2 * (∑ᶠ φ : Φ, φ.val ξ * Φ.realTensorEquiv u φ * conj (Φ.realTensorEquiv v φ)).re := by
  classical
  have := Fintype.ofFinite Φ
  simp only [finsum_eq_sum_of_fintype]
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [map_add, LinearMap.add_apply, hu, hu', Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib, Complex.add_re]
  | tmul r x =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
      simp only [map_add, hv, hv', Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
        Complex.add_re]
    | tmul s y =>
      have h := algebraMap_traceRiemannForm_apply Φ hstar ξ x y
      rw [finsum_eq_sum_of_fintype] at h
      simp only [LinearMap.BilinForm.baseChange_tmul, realTensorEquiv_tmul, Algebra.smul_def,
        map_mul, Complex.conj_ofReal]
      rw [mul_comm, h]
      have (φ : Φ) : φ.val ξ * (r * φ.val x) * (s * conj (φ.val y)) =
          ((r * s : ℝ) : ℂ) * (φ.val ξ * φ.val x * conj (φ.val y)) := by
        push_cast
        ring
      simp only [this, ← Finset.mul_sum, Complex.re_ofReal_mul]
      ring

/-- The complex scalars defined by `Φ` are similitudes of the real Riemann form:
`E_ξ(z u, z v) = |z|² E_ξ(u, v)`. In particular `E_ξ` is invariant under the complex structure of
`Φ`. -/
theorem baseChange_traceRiemannForm_complexScalarHom_mul_mul (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) (z : ℂ) (u v : ℝ ⊗[ℚ] E) :
    (traceRiemannForm ξ).baseChange ℝ (Φ.complexScalarHom z * u) (Φ.complexScalarHom z * v) =
      Complex.normSq z * (traceRiemannForm ξ).baseChange ℝ u v := by
  have := Fintype.ofFinite Φ
  simp only [baseChange_traceRiemannForm_apply Φ hstar, finsum_eq_sum_of_fintype]
  rw [mul_left_comm, ← Complex.re_ofReal_mul (Complex.normSq z), Finset.mul_sum]
  refine congrArg (fun w : ℂ ↦ 2 * w.re) (Finset.sum_congr rfl fun φ _ ↦ ?_)
  simp only [map_mul, realTensorEquiv_complexScalarHom, Pi.mul_apply,
    Complex.normSq_eq_conj_mul_self]
  ring

/-- The real Riemann form evaluated on a vector and its image under the complex structure of
`Φ`: `E_ξ(u, J u) = 2 ∑_{φ ∈ Φ} Im φ(ξ) |u_φ|²`, where `J u = i u` in the type coordinates. -/
theorem baseChange_traceRiemannForm_complexScalarHom_I_mul (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) (u : ℝ ⊗[ℚ] E) :
    (traceRiemannForm ξ).baseChange ℝ u (Φ.complexScalarHom Complex.I * u) =
      2 * ∑ᶠ φ : Φ, (φ.val ξ).im * Complex.normSq (Φ.realTensorEquiv u φ) := by
  classical
  have := Fintype.ofFinite Φ
  rw [baseChange_traceRiemannForm_apply Φ hstar]
  simp only [finsum_eq_sum_of_fintype, map_mul, realTensorEquiv_complexScalarHom, Pi.mul_apply,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.normSq_apply]
  ring

/-- **Positivity of the CM Riemann form** (Milne, *Complex Multiplication*, Example 2.9). The real
scalar extension of `E_ξ` satisfies `E_ξ(u, J u) > 0` for every nonzero `u ∈ ℝ ⊗[ℚ] E`, where `J`
is the complex structure of `Φ`, exactly when `Im φ(ξ) > 0` for every `φ ∈ Φ`. -/
theorem forall_pos_baseChange_traceRiemannForm_iff (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) :
    (∀ u : ℝ ⊗[ℚ] E, u ≠ 0 →
        0 < (traceRiemannForm ξ).baseChange ℝ u (Φ.complexScalarHom Complex.I * u)) ↔
      ∀ φ ∈ Φ, 0 < (φ ξ).im := by
  classical
  have := Fintype.ofFinite Φ
  simp only [baseChange_traceRiemannForm_complexScalarHom_I_mul Φ hstar,
    finsum_eq_sum_of_fintype]
  constructor
  · intro h φ hφ
    -- Test positivity on the vector with coordinate `1` at `φ` and `0` elsewhere.
    have hu : Φ.realTensorEquiv.symm (Pi.single ⟨φ, hφ⟩ 1) ≠ 0 := by
      simp [Pi.single_eq_zero_iff]
    have := h _ hu
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using this
  · intro h u hu
    have hz : Φ.realTensorEquiv u ≠ 0 := by simpa using hu
    obtain ⟨φ, hφ⟩ := Function.ne_iff.mp hz
    refine mul_pos two_pos (Finset.sum_pos' (fun ψ _ ↦ ?_) ⟨φ, Finset.mem_univ _, ?_⟩)
    · exact mul_nonneg (h ψ.val ψ.property).le (Complex.normSq_nonneg _)
    · exact mul_pos (h φ.val φ.property) (Complex.normSq_pos.mpr hφ)

end RealForm

section PolarizedLattice

variable {E : Type*} [CommRing E] [StarRing E] [Algebra ℚ E]

/-- **Polarized CM lattice data** of type `Φ` for a subring `O` of a CM algebra `E`, whose star
operation is complex conjugation at every complex embedding: a full `ℤ`-lattice `I ⊆ E` stable
under `O`, and an element `ξ` with `conj ξ = -ξ` and `Im φ(ξ) > 0` for every `φ ∈ Φ`, such that the
trace Riemann form `E_ξ(x, y) = Tr_{E/ℚ}(ξ x conj y)` is integral on `I`. Integrality says that
`I` lies in its dual lattice `I^#` for `E_ξ`. The sign conditions make the real scalar extension
of `E_ξ` positive, `E_ξ(u, J u) > 0` for every nonzero `u ∈ ℝ ⊗[ℚ] E`, where `J` is the complex
structure of `Φ` (`TauCeti.CMType.PolarizedLattice.baseChange_traceRiemannForm_pos`). -/
@[ext]
structure PolarizedLattice (Φ : CMType E) (O : Subring E) where
  /-- The star operation of `E` is complex conjugation at every complex embedding. -/
  map_star : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)
  /-- The lattice `I ⊆ E`. -/
  lattice : Submodule ℤ E
  /-- The lattice is full: finitely generated, with `ℚ`-span `E`. -/
  isFullLattice : lattice.IsFullLattice ℚ
  /-- The lattice is stable under multiplication by the subring `O`. -/
  mul_mem : ∀ a ∈ O, ∀ x ∈ lattice, a * x ∈ lattice
  /-- The parameter `ξ` of the Riemann form `E_ξ(x, y) = Tr_{E/ℚ}(ξ x conj y)`. -/
  ξ : E
  /-- `ξ` is totally imaginary: `conj ξ = -ξ`. -/
  star_ξ : star ξ = -ξ
  /-- `ξ` has positive imaginary part at every embedding of the CM type. -/
  im_pos : ∀ φ ∈ Φ, 0 < (φ ξ).im
  /-- The Riemann form is integral on the lattice: `I ⊆ I^#`. -/
  le_dualSubmodule : lattice ≤ (traceRiemannForm ξ).dualSubmodule lattice

namespace PolarizedLattice

variable {Φ : CMType E} {O : Subring E} (D : PolarizedLattice Φ O)

/-- The Riemann form of polarized CM lattice data takes integer values on the lattice. -/
theorem traceRiemannForm_mem_one {x y : E} (hx : x ∈ D.lattice) (hy : y ∈ D.lattice) :
    traceRiemannForm D.ξ x y ∈ (1 : Submodule ℤ ℚ) :=
  (LinearMap.BilinForm.mem_dualSubmodule _).mp (D.le_dualSubmodule hx) y hy

/-- The Riemann form of polarized CM lattice data is alternating. -/
theorem traceRiemannForm_self (x : E) : traceRiemannForm D.ξ x x = 0 :=
  TauCeti.traceRiemannForm_self D.star_ξ x

/-- **The polarization is positive**: the real scalar extension of `E_ξ` satisfies
`E_ξ(u, J u) > 0` for `u ≠ 0`, where `J` is the complex structure of `Φ`. -/
theorem baseChange_traceRiemannForm_pos [Module.Finite ℚ E] [IsReduced E] {u : ℝ ⊗[ℚ] E}
    (hu : u ≠ 0) :
    0 < (traceRiemannForm D.ξ).baseChange ℝ u (Φ.complexScalarHom Complex.I * u) :=
  (forall_pos_baseChange_traceRiemannForm_iff Φ D.map_star D.ξ).mpr D.im_pos u hu

/-- Polarized CM lattice data are **principally polarized** when the lattice is its own dual for
the Riemann form, `I = I^#`; equivalently, the polarization of `ℂ^Φ / Φ(I)` is principal. -/
def IsPrincipallyPolarized : Prop :=
  (traceRiemannForm D.ξ).dualSubmodule D.lattice = D.lattice

theorem isPrincipallyPolarized_def :
    D.IsPrincipallyPolarized ↔ (traceRiemannForm D.ξ).dualSubmodule D.lattice = D.lattice :=
  Iff.rfl

theorem isPrincipallyPolarized_iff_dualSubmodule_le :
    D.IsPrincipallyPolarized ↔ (traceRiemannForm D.ξ).dualSubmodule D.lattice ≤ D.lattice :=
  ⟨le_of_eq, fun h ↦ le_antisymm h D.le_dualSubmodule⟩

/-- Elementwise form of principality: polarized CM lattice data are principal when every `x`
with `E_ξ(x, I) ⊆ ℤ` lies in `I`. -/
theorem isPrincipallyPolarized_iff :
    D.IsPrincipallyPolarized ↔
      ∀ x, (∀ y ∈ D.lattice, traceRiemannForm D.ξ x y ∈ (1 : Submodule ℤ ℚ)) → x ∈ D.lattice := by
  rw [isPrincipallyPolarized_iff_dualSubmodule_le, le_iff_mem_imp_mem]
  simp only [LinearMap.BilinForm.mem_dualSubmodule]

/-- **Homothety of polarized CM lattice data**: a unit `u` carries `(I, ξ)` to
`(u I, ξ / (u conj u))`. It preserves the Riemann form,
`E_{ξ / (u conj u)}(u x, u y) = E_ξ(x, y)` (`TauCeti.traceRiemannForm_mul_inv_mul_star_inv`), and
polarized CM lattice data are considered up to these homotheties. -/
noncomputable instance : SMul Eˣ (PolarizedLattice Φ O) where
  smul u D :=
    { map_star := D.map_star
      lattice := u • D.lattice
      isFullLattice := have := D.isFullLattice; Submodule.IsFullLattice.pointwise_smul D.lattice u
      mul_mem a ha x hx := by
        rw [Submodule.mem_units_smul_iff_inv_mul_mem] at hx ⊢
        rw [mul_left_comm]
        exact D.mul_mem a ha _ hx
      ξ := D.ξ * ↑u⁻¹ * star (↑u⁻¹ : E)
      star_ξ := by
        rw [star_mul', star_mul', star_star, D.star_ξ]
        ring
      im_pos φ hφ := by
        have hne : φ (↑u⁻¹ : E) ≠ 0 := ((u⁻¹).isUnit.map φ).ne_zero
        rw [map_mul, map_mul, D.map_star, mul_assoc, Complex.mul_conj, Complex.im_mul_ofReal]
        exact mul_pos (D.im_pos φ hφ) (Complex.normSq_pos.mpr hne)
      le_dualSubmodule x hx := by
        rw [dualSubmodule_traceRiemannForm_units_smul, Submodule.mem_units_smul_iff_inv_mul_mem]
        exact D.le_dualSubmodule (Submodule.mem_units_smul_iff_inv_mul_mem.mp hx) }

@[simp]
theorem lattice_smul (u : Eˣ) : (u • D).lattice = u • D.lattice :=
  (rfl)

@[simp]
theorem ξ_smul (u : Eˣ) : (u • D).ξ = D.ξ * ↑u⁻¹ * star (↑u⁻¹ : E) :=
  (rfl)

theorem mem_lattice_smul {u : Eˣ} {x : E} : x ∈ (u • D).lattice ↔ ↑u⁻¹ * x ∈ D.lattice :=
  Submodule.mem_units_smul_iff_inv_mul_mem

noncomputable instance : MulAction Eˣ (PolarizedLattice Φ O) where
  one_smul D := by ext <;> simp
  mul_smul u v D := by
    ext x
    · simp [mul_smul]
    · simp only [ξ_smul, mul_inv_rev, Units.val_mul, star_mul']
      ring

/-- **Homothety preserves principality**: `(u I, ξ / (u conj u))` is principal exactly when `(I, ξ)`
is, since the dual lattice of `u I` is `u I^#`. -/
@[simp]
theorem isPrincipallyPolarized_smul_iff (u : Eˣ) :
    (u • D).IsPrincipallyPolarized ↔ D.IsPrincipallyPolarized := by
  simp only [IsPrincipallyPolarized, lattice_smul, ξ_smul,
    dualSubmodule_traceRiemannForm_units_smul]
  exact smul_left_cancel_iff u

end PolarizedLattice

end PolarizedLattice

end CMType

end TauCeti
