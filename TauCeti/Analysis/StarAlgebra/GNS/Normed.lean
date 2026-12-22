/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.StarAlgebra.GNS.Banach
public import TauCeti.Analysis.StarAlgebra.GNS.Uniqueness

/-!
# The GNS representation of a continuous positive functional on a normed star algebra

On a seminormed star algebra `A` with continuous involution, a continuous positive functional
`φ : StarPositiveFunctional A` extends by continuity to a positive functional `φ.completion hφ`
on the metric completion `UniformSpace.Completion A`. Positivity passes to the extension because
`x ↦ star x * x` is continuous and the nonnegative complex numbers form a closed set. Continuity
of `φ` is a genuine hypothesis here: on an incomplete normed star algebra a positive functional
need not be bounded.

When `A` is unital, its completion is a unital complex Banach star algebra, so the extension is
the only positive functional on the completion that agrees with `φ` on `A`
(`TauCeti.StarPositiveFunctional.eq_completion`): positive functionals on Banach star algebras
are automatically continuous. The bounds proved for Banach star algebras then restrict to `A`:

* `TauCeti.StarPositiveFunctional.apply_star_mul_star_mul_mul_le_of_continuous`:
  `φ (star b * star a * a * b) ≤ ‖star a * a‖ * φ (star b * b)`, so left multiplication is
  bounded on the GNS space of `φ`;
* `TauCeti.StarPositiveFunctional.norm_apply_le_mul_norm_of_continuous`: `‖φ a‖ ≤ (φ 1).re * ‖a‖`
  when the involution is isometric;
* `TauCeti.StarPositiveFunctional.exists_gns_of_continuous`: for an isometric involution, `φ` is
  the vector functional of a contractive unital cyclic `⋆`-representation on a Hilbert space.

The representation is the GNS representation of `φ` itself, on `φ.HilbertGNS`, and it is the same
as the GNS representation of the extension:
`TauCeti.StarPositiveFunctional.hilbertGNSCompletionEquiv` is the unitary from `φ.HilbertGNS`
onto `(φ.completion hφ).HilbertGNS` sending the class of `a` to the class of `a` and
intertwining the two representations. Its density statement uses that the class map of any
continuous positive functional on a topological star algebra is continuous
(`TauCeti.StarPositiveFunctional.continuous_hilbertClassMap`).

## References

* M. A. Rieffel, *C⋆-algebras*, Math 208 lectures, UC Berkeley, Spring 2008, notes by
  T. Johnson-Freyd, pp. 10–14.
-/

public section

noncomputable section

open UniformSpace
open scoped ComplexOrder InnerProductSpace

universe u

namespace TauCeti.StarPositiveFunctional

section ClassMap

variable {B : Type*} [NonUnitalRing B] [Module ℂ B] [StarRing B] [StarModule ℂ B]
  [IsScalarTower ℂ B B] [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousMul B]
  [ContinuousStar B] (ψ : StarPositiveFunctional B)

/-- For a continuous positive functional on a topological star algebra, the map sending an
element to its class in the completed GNS space is continuous: the square of the norm of the
class of `x` is `(ψ (star x * x)).re`. -/
theorem continuous_hilbertClassMap (hψ : Continuous ψ) : Continuous ψ.hilbertClassMap := by
  have hnorm : Continuous fun x => ‖ψ.hilbertClassMap x‖ := by
    have hsq : (fun x => ‖ψ.hilbertClassMap x‖) = fun x => √(ψ (star x * x)).re := by
      funext x
      rw [← ψ.norm_hilbertClassMap_sq x, Real.sqrt_sq (norm_nonneg _)]
    rw [hsq]
    fun_prop
  refine continuous_of_continuousAt_zero ψ.hilbertClassMap ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simpa using hnorm.tendsto 0

end ClassMap

section Completion

variable {A : Type u} [NonUnitalSeminormedRing A] [NormedSpace ℂ A] [StarRing A] [ContinuousStar A]
  (φ : StarPositiveFunctional A) (hφ : Continuous φ)

/-- The extension by continuity of a continuous positive functional on a seminormed star algebra
to the completion. It is positive because `x ↦ star x * x` is continuous and the nonnegative
complex numbers form a closed set. -/
def completion : StarPositiveFunctional (Completion A) where
  toLinearMap := (⟨φ.toLinearMap, hφ⟩ : A →L[ℂ] ℂ).fromCompletion.toLinearMap
  square_nonneg x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_le continuous_const (by fun_prop)
    | ih a =>
      simpa only [← Completion.coe_star, ← Completion.coe_mul', ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.coe_mk',
        toLinearMap_apply] using φ.square_nonneg a

/-- The extension of `φ` to the completion agrees with `φ` on `A`. -/
@[simp]
theorem completion_coe (a : A) : φ.completion hφ a = φ a :=
  ContinuousLinearMap.fromCompletion_apply_coe _ a

/-- The extension of `φ` to the completion is continuous. -/
@[fun_prop]
theorem continuous_completion : Continuous (φ.completion hφ) :=
  (⟨φ.toLinearMap, hφ⟩ : A →L[ℂ] ℂ).fromCompletion.continuous

/-- Restricting the extension of `φ` along the embedding into the completion gives back `φ`. -/
@[simp]
theorem completion_comp_coe :
    (φ.completion hφ).comp (Completion.coeNonUnitalStarAlgHom ℂ (E := A)) = φ :=
  ext fun a => by simp [comp_apply]

end Completion

variable {A : Type u} [SeminormedRing A] [NormedAlgebra ℂ A] [StarRing A]
  (φ : StarPositiveFunctional A) (hφ : Continuous φ)

include hφ

section ContinuousStar

variable [ContinuousStar A]

/-- A continuous positive functional on a unital complex seminormed star algebra with continuous
involution satisfies `φ (star b * star a * a * b) ≤ ‖star a * a‖ * φ (star b * b)`. -/
theorem apply_star_mul_star_mul_mul_le_of_continuous (a b : A) :
    φ (star b * star a * a * b) ≤ (‖star a * a‖ : ℂ) * φ (star b * b) := by
  simpa only [← Completion.coe_star, ← Completion.coe_mul', completion_coe, Completion.norm_coe]
    using (φ.completion hφ).apply_star_mul_star_mul_mul_le (a : Completion A) b

variable [StarModule ℂ A]

/-- **Uniqueness of the extension.** Every positive functional on the completion that agrees
with `φ` on `A` is the extension of `φ`. No continuity is assumed, since positive functionals on
the Banach star algebra `Completion A` are automatically continuous. -/
theorem eq_completion (ψ : StarPositiveFunctional (Completion A)) (h : ∀ a : A, ψ a = φ a) :
    ψ = φ.completion hφ :=
  ext fun x => congrFun (Completion.denseRange_coe.equalizer ψ.continuous
    (φ.continuous_completion hφ) (funext fun a => by simp [h])) x

/-- For a continuous positive functional on a unital complex seminormed star algebra with
continuous involution, left multiplication by any element is continuous on the GNS space. -/
theorem continuous_leftMul_of_continuous (a : A) : Continuous (φ.leftMul a) := by
  refine (φ.continuous_leftMul_iff a).mpr ⟨√‖star a * a‖, Real.sqrt_nonneg _, fun b => ?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  exact φ.apply_star_mul_star_mul_mul_le_of_continuous hφ a b

/-- The GNS representation of a continuous positive functional on a unital complex seminormed
star algebra with continuous involution sends `a` to an operator of norm at most
`√‖star a * a‖`. -/
theorem norm_boundedRepresentation_le_sqrt_of_continuous (a : A) :
    ‖φ.boundedRepresentation (φ.continuous_leftMul_of_continuous hφ) a‖ ≤ √‖star a * a‖ := by
  rw [boundedRepresentation_apply, φ.norm_hilbertLeftMul_le_iff _ (Real.sqrt_nonneg _)]
  intro b
  rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  exact φ.apply_star_mul_star_mul_mul_le_of_continuous hφ a b

/-- The GNS representation of the extension of `φ`, restricted to `A` along the embedding into
the completion. Its vector functional at the cyclic vector is `φ`. -/
private def completionRepresentation :
    A →⋆ₙₐ[ℂ] ((φ.completion hφ).HilbertGNS →L[ℂ] (φ.completion hφ).HilbertGNS) :=
  ((φ.completion hφ).boundedRepresentation
    (φ.completion hφ).continuous_leftMul).toNonUnitalStarAlgHom.comp
      (Completion.coeNonUnitalStarAlgHom ℂ)

private theorem completionRepresentation_apply (a : A) :
    φ.completionRepresentation hφ a =
      (φ.completion hφ).boundedRepresentation (φ.completion hφ).continuous_leftMul
        (a : Completion A) := by
  simp [completionRepresentation]

private theorem completionRepresentation_apply_hilbertCyclicVector (a : A) :
    φ.completionRepresentation hφ a (φ.completion hφ).hilbertCyclicVector =
      (φ.completion hφ).hilbertClassMap (a : Completion A) := by
  simp [completionRepresentation_apply]

private theorem denseRange_completionRepresentation :
    DenseRange fun a : A =>
      φ.completionRepresentation hφ a (φ.completion hφ).hilbertCyclicVector := by
  simp_rw [completionRepresentation_apply_hilbertCyclicVector]
  exact (φ.completion hφ).denseRange_hilbertClassMap.comp Completion.denseRange_coe
    ((φ.completion hφ).continuous_hilbertClassMap (φ.continuous_completion hφ))

private theorem inner_completionRepresentation (a : A) :
    ⟪(φ.completion hφ).hilbertCyclicVector,
      φ.completionRepresentation hφ a (φ.completion hφ).hilbertCyclicVector⟫_ℂ = φ a := by
  rw [completionRepresentation_apply_hilbertCyclicVector,
    inner_hilbertCyclicVector_hilbertClassMap, completion_coe]

/-- **The GNS space of `φ` is the GNS space of its extension.** The unitary from the completed
GNS space of a continuous positive functional `φ` onto that of its extension to the completion
of `A`, sending the class of `a` to the class of `a`. -/
def hilbertGNSCompletionEquiv : φ.HilbertGNS ≃ₗᵢ[ℂ] (φ.completion hφ).HilbertGNS :=
  φ.hilbertGNSEquiv (φ.completionRepresentation hφ) (φ.completion hφ).hilbertCyclicVector
    (φ.denseRange_completionRepresentation hφ) (φ.inner_completionRepresentation hφ)

/-- The GNS unitary of the completion sends the class of `a` to the class of `a`. -/
@[simp]
theorem hilbertGNSCompletionEquiv_hilbertClassMap (a : A) :
    φ.hilbertGNSCompletionEquiv hφ (φ.hilbertClassMap a) =
      (φ.completion hφ).hilbertClassMap (a : Completion A) := by
  rw [hilbertGNSCompletionEquiv, hilbertGNSEquiv_hilbertClassMap,
    completionRepresentation_apply_hilbertCyclicVector]

/-- The GNS unitary of the completion sends the cyclic vector to the cyclic vector. -/
@[simp]
theorem hilbertGNSCompletionEquiv_hilbertCyclicVector :
    φ.hilbertGNSCompletionEquiv hφ φ.hilbertCyclicVector =
      (φ.completion hφ).hilbertCyclicVector := by
  rw [hilbertCyclicVector_def, hilbertGNSCompletionEquiv_hilbertClassMap, Completion.coe_one,
    hilbertCyclicVector_def]

/-- The GNS unitary of the completion intertwines the GNS representation of `φ` with that of its
extension to the completion. -/
@[simp]
theorem hilbertGNSCompletionEquiv_boundedRepresentation (a : A) (v : φ.HilbertGNS) :
    φ.hilbertGNSCompletionEquiv hφ
        (φ.boundedRepresentation (φ.continuous_leftMul_of_continuous hφ) a v) =
      (φ.completion hφ).boundedRepresentation (φ.completion hφ).continuous_leftMul
        (a : Completion A) (φ.hilbertGNSCompletionEquiv hφ v) := by
  rw [boundedRepresentation_apply, hilbertGNSCompletionEquiv, hilbertGNSEquiv_hilbertLeftMul,
    completionRepresentation_apply]

end ContinuousStar

section NormedStarGroup

variable [NormedStarGroup A] [StarModule ℂ A]

/-- A continuous positive functional on a unital complex seminormed star algebra with isometric
involution satisfies `‖φ a‖ ≤ (φ 1).re * ‖a‖`. -/
theorem norm_apply_le_mul_norm_of_continuous (a : A) : ‖φ a‖ ≤ (φ 1).re * ‖a‖ := by
  simpa only [completion_coe, ← Completion.coe_one, Completion.norm_coe] using
    (φ.completion hφ).norm_apply_le_mul_norm (a : Completion A)

/-- The GNS representation of a continuous positive functional on a unital complex seminormed
star algebra with isometric involution is contractive. -/
theorem norm_boundedRepresentation_le_of_continuous (a : A) :
    ‖φ.boundedRepresentation (φ.continuous_leftMul_of_continuous hφ) a‖ ≤ ‖a‖ := by
  refine (φ.norm_boundedRepresentation_le_sqrt_of_continuous hφ a).trans
    (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩)
  simpa only [norm_star, pow_two] using norm_mul_le (star a) a

/-- **GNS construction for normed star algebras.** Every continuous positive functional `φ` on a
unital complex seminormed star algebra with isometric involution is the vector functional of a
contractive unital `⋆`-representation on a Hilbert space with a cyclic vector. -/
theorem exists_gns_of_continuous :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
      (∀ a, ‖π a‖ ≤ ‖a‖) ∧ DenseRange (fun a => π a ξ) ∧ ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a :=
  ⟨φ.HilbertGNS, inferInstance, inferInstance, inferInstance,
    φ.boundedRepresentation (φ.continuous_leftMul_of_continuous hφ), φ.hilbertCyclicVector,
    φ.norm_boundedRepresentation_le_of_continuous hφ,
    φ.denseRange_boundedRepresentation_hilbertCyclicVector _, fun a => by simp⟩

end NormedStarGroup

end TauCeti.StarPositiveFunctional
