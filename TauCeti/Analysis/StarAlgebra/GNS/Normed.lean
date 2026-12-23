/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.Normed.Algebra.Completion
public import TauCeti.Analysis.StarAlgebra.GNS.AutomaticContinuity
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded
import TauCeti.Analysis.StarAlgebra.GNS.Uniqueness

/-!
# The GNS representation of a continuous positive functional on a normed star algebra

On a topological star algebra `A` with a compatible uniform structure, a continuous positive
functional `φ : StarPositiveFunctional A` extends by continuity to a positive functional
`φ.completion hφ` on the completion `UniformSpace.Completion A`. Positivity passes to the
extension because `x ↦ star x * x` is continuous and the nonnegative complex numbers form a closed
set. No unit and no norm are needed for this. Continuity of `φ` is a genuine hypothesis here: on
an incomplete normed star algebra a positive functional need not be bounded.

The completed GNS spaces of `φ` and of its extension are the same:
`TauCeti.StarPositiveFunctional.hilbertGNSCompletionEquiv` is the unitary from `φ.HilbertGNS`
onto `(φ.completion hφ).HilbertGNS` sending the class of `a` to the class of `a`. It is the only
such unitary (`TauCeti.StarPositiveFunctional.eq_hilbertGNSCompletionEquiv`). Left multiplication
by `a` is bounded on one of the two spaces exactly when it is bounded on the other
(`TauCeti.StarPositiveFunctional.continuous_leftMul_completion_coe_iff`), and the unitary then
intertwines the two operators. The density statement of the unitary uses that the class map of
any continuous positive functional on a topological star algebra is continuous
(`TauCeti.StarPositiveFunctional.continuous_hilbertClassMap`).

When `A` is a unital seminormed algebra, its completion is a unital complex Banach star algebra,
so the extension is the only positive functional on the completion that agrees with `φ` on `A`
(`TauCeti.StarPositiveFunctional.eq_completion`): positive functionals on Banach star algebras
are automatically continuous. The bounds proved for Banach star algebras then restrict to `A`:

* `TauCeti.StarPositiveFunctional.apply_star_mul_star_mul_mul_le_of_continuous`:
  `φ (star b * star a * a * b) ≤ ‖star a * a‖ * φ (star b * b)`, so left multiplication is
  bounded on the GNS space of `φ`;
* `TauCeti.StarPositiveFunctional.norm_apply_le_mul_norm_of_continuous`: `‖φ a‖ ≤ (φ 1).re * ‖a‖`
  when the involution is isometric;
* `TauCeti.StarPositiveFunctional.exists_gns_of_continuous`: for an isometric involution, `φ` is
  the vector functional of a contractive unital cyclic `⋆`-representation on a Hilbert space.

The representation is the GNS representation of `φ` itself, on `φ.HilbertGNS`, and the unitary
above intertwines it with the GNS representation of the extension. The statements for Banach
star algebras in `TauCeti.Analysis.StarAlgebra.GNS.Banach` are the special case in which
continuity of `φ` is automatic.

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

section Completion

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [UniformContinuousConstSMul ℂ A] [StarRing A] [ContinuousStar A]
  (φ : StarPositiveFunctional A) (hφ : Continuous φ)

/-- The extension by continuity of a continuous positive functional on a topological star algebra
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

/-- **Uniqueness of continuous extensions.** Every continuous positive functional on the
completion that agrees with `φ` on `A` is the extension of `φ`. -/
theorem eq_completion_of_continuous (ψ : StarPositiveFunctional (Completion A))
    (hψ : Continuous ψ) (h : ∀ a : A, ψ a = φ a) : ψ = φ.completion hφ :=
  ext fun x => congrFun (Completion.denseRange_coe.equalizer hψ
    (φ.continuous_completion hφ) (funext fun a => by simp [h])) x

section HilbertGNS

variable [StarModule ℂ A] [IsScalarTower ℂ A A]

/-- The class of `a` in the completed GNS space of the extension of `φ` has the norm of the class
of `a` in the completed GNS space of `φ`. -/
private theorem norm_hilbertClassMap_completion_coe (a : A) :
    ‖(φ.completion hφ).hilbertClassMap (a : Completion A)‖ = ‖φ.hilbertClassMap a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_hilbertClassMap_sq, norm_hilbertClassMap_sq, ← Completion.coe_star,
    ← Completion.coe_mul', completion_coe]

/-- **The GNS space of `φ` is the GNS space of its extension.** The unitary from the completed
GNS space of a continuous positive functional `φ` onto that of its extension to the completion
of `A`, sending the class of `a` to the class of `a`. -/
def hilbertGNSCompletionEquiv : φ.HilbertGNS ≃ₗᵢ[ℂ] (φ.completion hφ).HilbertGNS :=
  φ.hilbertGNSEquivOfDenseRange
    ((φ.completion hφ).hilbertClassMap ∘ₗ (Completion.toComplL (S := ℂ)).toLinearMap)
    ((φ.completion hφ).denseRange_hilbertClassMap.comp Completion.denseRange_coe
      ((φ.completion hφ).continuous_hilbertClassMap (φ.continuous_completion hφ)))
    (φ.norm_hilbertClassMap_completion_coe hφ)

/-- The GNS unitary of the completion sends the class of `a` to the class of `a`. -/
@[simp]
theorem hilbertGNSCompletionEquiv_hilbertClassMap (a : A) :
    φ.hilbertGNSCompletionEquiv hφ (φ.hilbertClassMap a) =
      (φ.completion hφ).hilbertClassMap (a : Completion A) :=
  φ.hilbertGNSEquivOfDenseRange_hilbertClassMap _ _ _ a

/-- The inverse GNS unitary of the completion sends the class of `a` to the class of `a`. -/
@[simp]
theorem hilbertGNSCompletionEquiv_symm_hilbertClassMap (a : A) :
    (φ.hilbertGNSCompletionEquiv hφ).symm ((φ.completion hφ).hilbertClassMap (a : Completion A)) =
      φ.hilbertClassMap a :=
  φ.hilbertGNSEquivOfDenseRange_symm_apply _ _ _ a

/-- A linear isometric equivalence sending the class of each `a` to the class of `a` is the GNS
unitary of the completion. -/
theorem eq_hilbertGNSCompletionEquiv (U : φ.HilbertGNS ≃ₗᵢ[ℂ] (φ.completion hφ).HilbertGNS)
    (hU : ∀ a : A, U (φ.hilbertClassMap a) = (φ.completion hφ).hilbertClassMap (a : Completion A)) :
    U = φ.hilbertGNSCompletionEquiv hφ :=
  φ.eq_hilbertGNSEquivOfDenseRange _ _ _ U hU

/-- Left multiplication by `a` is continuous on the GNS space of the extension of `φ` if and only
if it is continuous on the GNS space of `φ`: the quadratic bound that characterizes continuity
passes from `A` to the completion by density. -/
@[simp]
theorem continuous_leftMul_completion_coe_iff (a : A) :
    Continuous ((φ.completion hφ).leftMul (a : Completion A)) ↔ Continuous (φ.leftMul a) := by
  simp_rw [continuous_leftMul_iff]
  refine exists_congr fun R => and_congr_right fun _ => ⟨fun h b => ?_, fun h x => ?_⟩
  · simpa only [← Completion.coe_star, ← Completion.coe_mul', completion_coe] using h b
  · induction x using Completion.induction_on with
    | hp =>
      exact isClosed_le ((φ.continuous_completion hφ).comp (by fun_prop))
        (continuous_const.mul ((φ.continuous_completion hφ).comp (by fun_prop)))
    | ih b => simpa only [← Completion.coe_star, ← Completion.coe_mul', completion_coe] using h b

/-- The GNS unitary of the completion intertwines bounded GNS left multiplication by `a` on the
GNS space of `φ` with GNS left multiplication by `a` on that of its extension. -/
@[simp]
theorem hilbertGNSCompletionEquiv_hilbertLeftMul {a : A} (ha : Continuous (φ.leftMul a))
    (v : φ.HilbertGNS) :
    φ.hilbertGNSCompletionEquiv hφ (φ.hilbertLeftMul ha v) =
      (φ.completion hφ).hilbertLeftMul ((φ.continuous_leftMul_completion_coe_iff hφ a).mpr ha)
        (φ.hilbertGNSCompletionEquiv hφ v) :=
  φ.hilbertGNSEquivOfDenseRange_hilbertLeftMul _ _ _ ha (ContinuousLinearMap.continuous _)
    (fun b => by simp [Completion.coe_mul']) v

/-- The inverse GNS unitary of the completion intertwines bounded GNS left multiplication by `a`
on the GNS space of the extension of `φ` with GNS left multiplication by `a` on that of `φ`. -/
@[simp]
theorem hilbertGNSCompletionEquiv_symm_hilbertLeftMul {a : A}
    (ha : Continuous ((φ.completion hφ).leftMul (a : Completion A)))
    (w : (φ.completion hφ).HilbertGNS) :
    (φ.hilbertGNSCompletionEquiv hφ).symm ((φ.completion hφ).hilbertLeftMul ha w) =
      φ.hilbertLeftMul ((φ.continuous_leftMul_completion_coe_iff hφ a).mp ha)
        ((φ.hilbertGNSCompletionEquiv hφ).symm w) :=
  φ.hilbertGNSEquivOfDenseRange_symm_apply_apply _ _ _ _ (ContinuousLinearMap.continuous _)
    (fun b => by simp [Completion.coe_mul']) w

end HilbertGNS

end Completion

section Unital

variable {A : Type u} [Ring A] [Algebra ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [UniformContinuousConstSMul ℂ A] [StarRing A] [ContinuousStar A]
  [StarModule ℂ A] (φ : StarPositiveFunctional A) (hφ : Continuous φ)

/-- The GNS unitary of the completion sends the cyclic vector to the cyclic vector. -/
@[simp]
theorem hilbertGNSCompletionEquiv_hilbertCyclicVector :
    φ.hilbertGNSCompletionEquiv hφ φ.hilbertCyclicVector =
      (φ.completion hφ).hilbertCyclicVector := by
  rw [hilbertCyclicVector_def, hilbertGNSCompletionEquiv_hilbertClassMap, Completion.coe_one,
    hilbertCyclicVector_def]

/-- The inverse GNS unitary of the completion sends the cyclic vector to the cyclic vector. -/
@[simp]
theorem hilbertGNSCompletionEquiv_symm_hilbertCyclicVector :
    (φ.hilbertGNSCompletionEquiv hφ).symm (φ.completion hφ).hilbertCyclicVector =
      φ.hilbertCyclicVector := by
  rw [LinearIsometryEquiv.symm_apply_eq, hilbertGNSCompletionEquiv_hilbertCyclicVector]

end Unital

section Seminormed

variable {A : Type u} [NonUnitalSeminormedRing A] [NormedSpace ℂ A] [StarRing A]
  [ContinuousStar A] (φ : StarPositiveFunctional A) (hφ : Continuous φ)

/-- Restricting the extension of `φ` along the canonical map into the completion gives
back `φ`. -/
@[simp]
theorem completion_comp_coe :
    (φ.completion hφ).comp (Completion.coeNonUnitalStarAlgHom ℂ (E := A)) = φ :=
  ext fun a => by simp [comp_apply]

end Seminormed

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
  φ.eq_completion_of_continuous hφ ψ ψ.continuous h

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

/-- The GNS unitary of the completion intertwines the GNS representation of `φ` with that of its
extension to the completion. -/
@[simp]
theorem hilbertGNSCompletionEquiv_boundedRepresentation (a : A) (v : φ.HilbertGNS) :
    φ.hilbertGNSCompletionEquiv hφ
        (φ.boundedRepresentation (φ.continuous_leftMul_of_continuous hφ) a v) =
      (φ.completion hφ).boundedRepresentation
        ((φ.completion hφ).continuous_leftMul_of_continuous (φ.continuous_completion hφ))
        (a : Completion A) (φ.hilbertGNSCompletionEquiv hφ v) := by
  rw [boundedRepresentation_apply, boundedRepresentation_apply,
    hilbertGNSCompletionEquiv_hilbertLeftMul]

/-- The inverse GNS unitary of the completion intertwines the GNS representation of the extension
of `φ` to the completion with that of `φ`. -/
@[simp]
theorem hilbertGNSCompletionEquiv_symm_boundedRepresentation (a : A)
    (w : (φ.completion hφ).HilbertGNS) :
    (φ.hilbertGNSCompletionEquiv hφ).symm
        ((φ.completion hφ).boundedRepresentation
          ((φ.completion hφ).continuous_leftMul_of_continuous (φ.continuous_completion hφ))
          (a : Completion A) w) =
      φ.boundedRepresentation (φ.continuous_leftMul_of_continuous hφ) a
        ((φ.hilbertGNSCompletionEquiv hφ).symm w) := by
  rw [LinearIsometryEquiv.symm_apply_eq, hilbertGNSCompletionEquiv_boundedRepresentation,
    LinearIsometryEquiv.apply_symm_apply]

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
