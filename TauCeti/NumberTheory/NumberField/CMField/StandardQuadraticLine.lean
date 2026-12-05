/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.Algebra.Star.StarLinearSelf
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.NumberTheory.NumberField.CMField.Trace
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Complexification

/-!
# The standard quadratic line of a CM field

Let `K` be a CM field with complex conjugation `x ↦ conj x` and maximal real subfield `K⁺`. The
conjugate-linear self-maps `V₀ = K →ₗ⋆[K] K` of `K`, the maps `f_a (x) = a · conj x`, form a line
over `K` (`TauCeti.StarLinearSelf.equivSelf`). With the rational quadratic form
`Q₀(f_a) = Tr_{K⁺/ℚ}(a · conj a)` (`TauCeti.StarLinearSelf.normForm`), whose polar form is
`[f_a, f_b]₀ = Tr_{K/ℚ}(a · conj b)` (`TauCeti.StarLinearSelf.traceForm`), it is the standard
quadratic CM line of Andreatta, Goren, Howard and Madapusi Pera: a positive definite rational
quadratic space of dimension `[K : ℚ]`, with the integral lattice `{f_a | a ∈ 𝓞 K}` on which `Q₀`
and `[·, ·]₀` take integer values.

Its Hodge line is metrized by the squared norm `‖z‖² = |[z, conj z]₀|`, where `[·, ·]₀` is extended
complex-bilinearly to the complexification and `z ↦ conj z` is the complex conjugation fixing the
real points. Since `Q₀` is positive definite, `[z, conj z]₀` is a positive real number for every
`z ≠ 0`, so the absolute value is redundant and the squared norm is positive on every nonzero
vector. We define this squared norm, `TauCeti.StarLinearSelf.hodgeNormSq`, on the whole
complexification `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V₀)` of the real quadratic space `ℝ ⊗[ℚ] V₀`; it scales by `|λ|²`
and is preserved by isomorphisms of CM fields.

## Main definitions

* `TauCeti.StarLinearSelf.integralLattice K`: the lattice of maps `x ↦ a · conj x` with `a` an
  algebraic integer.
* `TauCeti.StarLinearSelf.hodgeNormSq K z`: the squared norm `|[z, conj z]₀|` on the
  complexification.

## Main results

* `TauCeti.StarLinearSelf.normForm_apply_eq_trace_maximalRealSubfield`:
  `Q₀(f) = Tr_{K⁺/ℚ}(f(1) · conj (f(1)))`.
* `TauCeti.StarLinearSelf.normForm_posDef`: `Q₀` is positive definite.
* `TauCeti.StarLinearSelf.exists_intCast_traceForm` and
  `TauCeti.StarLinearSelf.exists_intCast_normForm`: `[·, ·]₀` and `Q₀` are integral on the
  integral lattice.
* `TauCeti.StarLinearSelf.zero_lt_baseChange_tmulConj` and
  `TauCeti.StarLinearSelf.ofReal_hodgeNormSq`: `[z, conj z]₀` is a positive real number for `z ≠ 0`,
  equal to `‖z‖²`.
* `TauCeti.StarLinearSelf.hodgeNormSq_pos`, `TauCeti.StarLinearSelf.hodgeNormSq_smul` and
  `TauCeti.StarLinearSelf.hodgeNormSq_congr`: positivity, scaling by `|λ|²` and invariance under
  isomorphisms of CM fields.

## References

* F. Andreatta, E. Z. Goren, B. Howard, K. Madapusi Pera, *Faltings heights of abelian varieties
  with complex multiplication*, Ann. of Math. 187 (2018), §3.6 and §9.4.
-/

public section

noncomputable section

open NumberField NumberField.IsCMField
open LinearMap (BilinForm)
open scoped ComplexOrder TensorProduct

namespace TauCeti

namespace StarLinearSelf

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

variable {K}

/-- **The norm form of the standard CM line** is `Q₀(f) = Tr_{K⁺/ℚ}(f(1) · conj (f(1)))`, the
trace from the maximal real subfield; in particular `Q₀(f_a) = Tr_{K⁺/ℚ}(a · conj a)`. -/
theorem normForm_apply_eq_trace_maximalRealSubfield (f : K →ₗ⋆[K] K) :
    normForm K f =
      Algebra.trace ℚ K⁺ ⟨f 1 * star (f 1), mul_star_mem_maximalRealSubfield (f 1)⟩ := by
  rw [normForm_apply, trace_mul_star_eq_two_mul_trace_maximalRealSubfield]
  ring

/-- The trace form of a CM field is positive on every nonzero vector. -/
theorem traceForm_self_pos {f : K →ₗ⋆[K] K} (hf : f ≠ 0) : 0 < traceForm K f f := by
  rw [traceForm_apply]
  exact trace_mul_star_pos fun h ↦ hf (LinearMap.ext_ring (by simpa using h))

/-- **The norm form of the standard CM line is positive definite.** -/
theorem normForm_posDef : (normForm K).PosDef := fun f hf ↦ by
  rw [normForm_apply, ← traceForm_apply]
  exact half_pos (traceForm_self_pos hf)

/-! ### The integral lattice -/

variable (K) in
/-- **The integral lattice** of the standard CM line: the maps `x ↦ a · conj x` with `a` an
algebraic integer, that is `f(1) ∈ 𝓞 K`. -/
def integralLattice : Submodule ℤ (K →ₗ⋆[K] K) :=
  (integralClosure ℤ K).toSubmodule.comap ((equivSelf K).toLinearMap.restrictScalars ℤ)

theorem mem_integralLattice_iff {f : K →ₗ⋆[K] K} :
    f ∈ integralLattice K ↔ IsIntegral ℤ (f 1) := by
  simp [integralLattice, mem_integralClosure_iff]

@[simp]
theorem equivSelf_symm_mem_integralLattice_iff {a : K} :
    (equivSelf K).symm a ∈ integralLattice K ↔ IsIntegral ℤ a := by
  simp [mem_integralLattice_iff]

/-- The trace form takes integer values on the integral lattice. -/
theorem exists_intCast_traceForm {f g : K →ₗ⋆[K] K} (hf : f ∈ integralLattice K)
    (hg : g ∈ integralLattice K) : ∃ n : ℤ, traceForm K f g = n := by
  rw [traceForm_apply]
  exact exists_intCast_trace_mul_star (mem_integralLattice_iff.mp hf)
    (mem_integralLattice_iff.mp hg)

/-- The norm form takes integer values on the integral lattice. -/
theorem exists_intCast_normForm {f : K →ₗ⋆[K] K} (hf : f ∈ integralLattice K) :
    ∃ n : ℤ, normForm K f = n := by
  rw [normForm_apply_eq_trace_maximalRealSubfield]
  exact exists_intCast_trace_maximalRealSubfield_mul_star (mem_integralLattice_iff.mp hf)

/-! ### The positive metric on the complexification -/

variable (K) in
/-- **The squared Hodge norm** `‖z‖² = |[z, conj z]₀|` on the complexification of the real quadratic
space `ℝ ⊗[ℚ] V₀`, where `[·, ·]₀` is the trace form extended complex-bilinearly and `z ↦ conj z` is
complex conjugation of the scalars. The absolute value is redundant: `[z, conj z]₀` is a positive
real number for `z ≠ 0` (`TauCeti.StarLinearSelf.ofReal_hodgeNormSq`). -/
def hodgeNormSq (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] (K →ₗ⋆[K] K))) : ℝ :=
  ‖BilinForm.baseChange ℂ (BilinForm.baseChange ℝ (traceForm K)) z (tmulConj _ z)‖

/-- **`[z, conj z]₀` is a positive real number** for every nonzero `z` in the complexification. -/
theorem zero_lt_baseChange_tmulConj {z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] (K →ₗ⋆[K] K))} (hz : z ≠ 0) :
    0 < BilinForm.baseChange ℂ (BilinForm.baseChange ℝ (traceForm K)) z (tmulConj _ z) := by
  have hsymm : (BilinForm.baseChange ℝ (traceForm K)).IsSymm :=
    BilinForm.isSymm_iff.mpr (BilinForm.IsSymm.baseChange ℝ
      (BilinForm.isSymm_iff.mp traceForm_isSymm))
  have hpos : (BilinForm.baseChange ℝ (traceForm K)).toQuadraticMap.PosDef :=
    (BilinForm.posDef_toQuadraticMap_baseChange_iff _).mpr fun f hf ↦
      traceForm_self_pos hf
  have hz' : tmulConj _ z ≠ 0 := fun h ↦ hz (by rw [← tmulConj_tmulConj _ z, h, map_zero])
  rw [← BilinForm.sesqComplexification_tmulConj_left]
  exact BilinForm.sesqComplexification_self_pos hsymm hpos hz'

/-- The squared Hodge norm is the bilinear value `[z, conj z]₀` itself. -/
theorem ofReal_hodgeNormSq (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] (K →ₗ⋆[K] K))) :
    (hodgeNormSq K z : ℂ) =
      BilinForm.baseChange ℂ (BilinForm.baseChange ℝ (traceForm K)) z (tmulConj _ z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hodgeNormSq]
  · exact (Complex.eq_coe_norm_of_nonneg (zero_lt_baseChange_tmulConj hz).le).symm

/-- **The squared Hodge norm is positive** on every nonzero vector. -/
theorem hodgeNormSq_pos {z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] (K →ₗ⋆[K] K))} (hz : z ≠ 0) :
    0 < hodgeNormSq K z :=
  norm_pos_iff.mpr (zero_lt_baseChange_tmulConj hz).ne'

@[simp]
theorem hodgeNormSq_zero : hodgeNormSq K 0 = 0 := by
  simp [hodgeNormSq]

/-- **The squared Hodge norm scales by `|λ|²`.** -/
theorem hodgeNormSq_smul (c : ℂ) (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] (K →ₗ⋆[K] K))) :
    hodgeNormSq K (c • z) = ‖c‖ ^ 2 * hodgeNormSq K z := by
  simp only [hodgeNormSq, LinearMap.map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
    smul_eq_mul, norm_mul, Complex.norm_conj]
  ring

/-- **An isomorphism of CM fields preserves the squared Hodge norm**, for the complexification of
the transport `f ↦ e ∘ f ∘ e⁻¹`. -/
theorem hodgeNormSq_congr {K' : Type*} [Field K'] [NumberField K'] [IsCMField K']
    (e : K ≃⋆+* K') (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] (K →ₗ⋆[K] K))) :
    hodgeNormSq K' ((((congr e).toLinearMap.baseChange ℝ).baseChange ℂ) z) = hodgeNormSq K z := by
  have hℝ (v w : ℝ ⊗[ℚ] (K →ₗ⋆[K] K)) :
      BilinForm.baseChange ℝ (traceForm K') ((congr e).toLinearMap.baseChange ℝ v)
        ((congr e).toLinearMap.baseChange ℝ w) = BilinForm.baseChange ℝ (traceForm K) v w :=
    BilinForm.baseChange_baseChange_baseChange (fun f g ↦ traceForm_congr e f g) v w
  rw [hodgeNormSq, hodgeNormSq, tmulConj_baseChange,
    BilinForm.baseChange_baseChange_baseChange hℝ]

end StarLinearSelf

end TauCeti
