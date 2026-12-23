/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.StarAlgebra.GNS.Bounded
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Unitary uniqueness of cyclic realizations of a positive functional

Let `φ : StarPositiveFunctional A` be a positive functional on a complex star algebra `A`, and let
`π` be a `⋆`-representation of `A` by bounded operators on a Hilbert space `H` with a vector `ξ`
such that `⟪ξ, π a ξ⟫ = φ a` for every `a`. Then `‖π a ξ‖` is the norm of the class of `a` in the
completed GNS space `φ.HilbertGNS`, and left multiplication by every element of `A` is bounded on
the GNS space (`TauCeti.StarPositiveFunctional.continuous_leftMul_of_inner_apply_eq`). If moreover
the orbit `{π a ξ}` is dense, then `φ.HilbertGNS` and `H` are identified by the unitary
`TauCeti.StarPositiveFunctional.hilbertGNSEquiv`, which sends the class of `a` to `π a ξ` and
intertwines left multiplication with `π`. In the unital case it is the unique unitary sending the
canonical cyclic vector to `ξ` and intertwining the GNS representation with `π`
(`TauCeti.StarPositiveFunctional.existsUnique_hilbertGNSEquiv`).

The unitary is a case of a more general construction,
`TauCeti.StarPositiveFunctional.hilbertGNSEquivOfDenseRange`: any linear map `f` from `A` into a
complex Banach space `H` with dense range, such that `f a` has the norm of the class of `a`,
induces a linear isometric equivalence from `φ.HilbertGNS` onto `H` sending the class of `a` to
`f a`. Here `f a = π a ξ`. The general form needs no representation on `H`, so it also compares
the GNS spaces of two functionals, as in `TauCeti.Analysis.StarAlgebra.GNS.Normed`.

No norm, topology or completeness is assumed on `A`, no normalization of `φ`, and `φ = 0` and
`H = 0` are allowed. The representation is any linear, multiplicative, star-preserving map into
`H →L[ℂ] H`, unital or not. This follows the C⋆-algebra statement
`PositiveLinearMap.existsUnique_gnsEquiv` (in `TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness`),
which concerns Mathlib's GNS construction for positive maps on C⋆-algebras, and extends it to
algebraically positive functionals on arbitrary star algebras.

## References

* G. J. Murphy, *C⋆-Algebras and Operator Theory*, Theorem 3.4.1 and §5.1.
* M. A. Rieffel, *C⋆-algebras*, Math 208 lectures, UC Berkeley, Spring 2008, notes by
  T. Johnson-Freyd, pp. 10–14.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti.StarPositiveFunctional

section OfDenseRange

variable {A H : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (φ : StarPositiveFunctional A) (f : A →ₗ[ℂ] H) (hf : DenseRange f)
  (hnorm : ∀ a, ‖f a‖ = ‖φ.hilbertClassMap a‖)

/-- The linear isometric equivalence from the completed GNS space of `φ` onto a complex Banach
space `H`, induced by a linear map `f : A →ₗ[ℂ] H` with dense range such that `f a` has the norm
of the class of `a`. It sends the class of `a` to `f a`. -/
def hilbertGNSEquivOfDenseRange : φ.HilbertGNS ≃ₗᵢ[ℂ] H :=
  (LinearEquiv.refl ℂ A).extendOfIsometry φ.hilbertClassMap f φ.denseRange_hilbertClassMap hf
    hnorm

/-- The equivalence induced by `f` takes the class of `a` to `f a`. -/
@[simp]
theorem hilbertGNSEquivOfDenseRange_hilbertClassMap (a : A) :
    φ.hilbertGNSEquivOfDenseRange f hf hnorm (φ.hilbertClassMap a) = f a :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a

/-- The inverse of the equivalence induced by `f` takes `f a` to the class of `a`. -/
@[simp]
theorem hilbertGNSEquivOfDenseRange_symm_apply (a : A) :
    (φ.hilbertGNSEquivOfDenseRange f hf hnorm).symm (f a) = φ.hilbertClassMap a :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ a

/-- A linear isometric equivalence sending each GNS class `[a]` to `f a` is the equivalence
induced by `f`. -/
theorem eq_hilbertGNSEquivOfDenseRange (U : φ.HilbertGNS ≃ₗᵢ[ℂ] H)
    (hU : ∀ a, U (φ.hilbertClassMap a) = f a) : U = φ.hilbertGNSEquivOfDenseRange f hf hnorm :=
  LinearIsometryEquiv.ext fun v => congrFun (φ.denseRange_hilbertClassMap.equalizer U.continuous
    (φ.hilbertGNSEquivOfDenseRange f hf hnorm).continuous (funext fun a => by simp [hU])) v

/-- The equivalence induced by `f` intertwines bounded GNS left multiplication by `a` with any
continuous map `T` on `H` satisfying `T (f b) = f (a * b)`. -/
theorem hilbertGNSEquivOfDenseRange_hilbertLeftMul {a : A} (ha : Continuous (φ.leftMul a))
    {T : H → H} (hT : Continuous T) (hTf : ∀ b, T (f b) = f (a * b)) (v : φ.HilbertGNS) :
    φ.hilbertGNSEquivOfDenseRange f hf hnorm (φ.hilbertLeftMul ha v) =
      T (φ.hilbertGNSEquivOfDenseRange f hf hnorm v) := by
  refine φ.denseRange_hilbertClassMap.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  simp [hTf]

/-- The inverse of the equivalence induced by `f` intertwines any continuous map `T` on `H`
satisfying `T (f b) = f (a * b)` with bounded GNS left multiplication by `a`. -/
theorem hilbertGNSEquivOfDenseRange_symm_apply_apply {a : A} (ha : Continuous (φ.leftMul a))
    {T : H → H} (hT : Continuous T) (hTf : ∀ b, T (f b) = f (a * b)) (w : H) :
    (φ.hilbertGNSEquivOfDenseRange f hf hnorm).symm (T w) =
      φ.hilbertLeftMul ha ((φ.hilbertGNSEquivOfDenseRange f hf hnorm).symm w) := by
  rw [LinearIsometryEquiv.symm_apply_eq, φ.hilbertGNSEquivOfDenseRange_hilbertLeftMul f hf hnorm
    ha hT hTf, LinearIsometryEquiv.apply_symm_apply]

end OfDenseRange

section NonUnital

variable {A H F : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FunLike F A (H →L[ℂ] H)] [StarHomClass F A (H →L[ℂ] H)]
  (φ : StarPositiveFunctional A) (π : F) (ξ : H)

section MulHom

variable [MulHomClass F A (H →L[ℂ] H)]

omit [StarModule ℂ A] [IsScalarTower ℂ A A] in
/-- If `π` realizes `φ` at `ξ`, then the inner products of orbit vectors are the GNS inner
products. -/
theorem inner_apply_apply_of_inner_apply_eq (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a) (a b : A) :
    ⟪π a ξ, π b ξ⟫_ℂ = φ (star a * b) := by
  rw [← inner_star_mul_right, hf]

/-- If `π` realizes `φ` at `ξ`, then each orbit vector `π a ξ` has the norm of the class of `a`
in the completed GNS space. -/
theorem norm_apply_eq_norm_hilbertClassMap (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a) (a : A) :
    ‖π a ξ‖ = ‖φ.hilbertClassMap a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [φ.norm_hilbertClassMap_sq, ← φ.inner_apply_apply_of_inner_apply_eq π ξ hf a a,
    ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]

/-- If some multiplicative star-preserving map into bounded operators realizes `φ` at a vector,
then left multiplication by every element of `A` is continuous on the GNS space. -/
theorem continuous_leftMul_of_inner_apply_eq (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a) (a : A) :
    Continuous (φ.leftMul a) :=
  (φ.continuous_leftMul_iff a).mpr ⟨‖π a‖, norm_nonneg _,
    φ.apply_star_mul_self_le_of_cstar (ContinuousLinearMap.innerPositiveLinearMap ℂ ξ) π
      (fun x => by simp [hf]) le_rfl⟩

end MulHom

variable [NonUnitalAlgHomClass F ℂ A (H →L[ℂ] H)]

variable (hcyc : DenseRange (fun a : A => π a ξ)) (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a)

/-- The unitary from the completed GNS space of `φ` onto a cyclic realization `(π, ξ)` of `φ`.
It sends the class of `a` to `π a ξ`. -/
def hilbertGNSEquiv : φ.HilbertGNS ≃ₗᵢ[ℂ] H :=
  φ.hilbertGNSEquivOfDenseRange
    ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp (LinearMap.ofClass π)) hcyc
    (φ.norm_apply_eq_norm_hilbertClassMap π ξ hf)

/-- The GNS unitary takes the class of `a` to the orbit vector `π a ξ`. -/
@[simp]
theorem hilbertGNSEquiv_hilbertClassMap (a : A) :
    φ.hilbertGNSEquiv π ξ hcyc hf (φ.hilbertClassMap a) = π a ξ :=
  φ.hilbertGNSEquivOfDenseRange_hilbertClassMap _ hcyc _ a

/-- The inverse GNS unitary takes the orbit vector `π a ξ` to the class of `a`. -/
@[simp]
theorem hilbertGNSEquiv_symm_apply (a : A) :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm (π a ξ) = φ.hilbertClassMap a :=
  φ.hilbertGNSEquivOfDenseRange_symm_apply _ hcyc _ a

/-- The GNS unitary intertwines bounded GNS left multiplication by `a` with `π a`. -/
@[simp]
theorem hilbertGNSEquiv_hilbertLeftMul {a : A} (ha : Continuous (φ.leftMul a))
    (v : φ.HilbertGNS) :
    φ.hilbertGNSEquiv π ξ hcyc hf (φ.hilbertLeftMul ha v) =
      π a (φ.hilbertGNSEquiv π ξ hcyc hf v) :=
  φ.hilbertGNSEquivOfDenseRange_hilbertLeftMul _ hcyc _ ha (π a).continuous
    (fun b => by simp [map_mul]) v

/-- The inverse GNS unitary intertwines `π a` with bounded GNS left multiplication by `a`. -/
@[simp]
theorem hilbertGNSEquiv_symm_apply_apply {a : A} (ha : Continuous (φ.leftMul a)) (w : H) :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm (π a w) =
      φ.hilbertLeftMul ha ((φ.hilbertGNSEquiv π ξ hcyc hf).symm w) :=
  φ.hilbertGNSEquivOfDenseRange_symm_apply_apply _ hcyc _ ha (π a).continuous
    (fun b => by simp [map_mul]) w

/-- A linear isometric equivalence sending each GNS class `[a]` to `π a ξ` is the GNS unitary. -/
theorem eq_hilbertGNSEquiv (U : φ.HilbertGNS ≃ₗᵢ[ℂ] H)
    (hU : ∀ a, U (φ.hilbertClassMap a) = π a ξ) : U = φ.hilbertGNSEquiv π ξ hcyc hf :=
  φ.eq_hilbertGNSEquivOfDenseRange _ hcyc _ U hU

end NonUnital

section Unital

variable {A H F : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FunLike F A (H →L[ℂ] H)] [AlgHomClass F ℂ A (H →L[ℂ] H)] [StarHomClass F A (H →L[ℂ] H)]
  (φ : StarPositiveFunctional A) (π : F) (ξ : H)
  (hcyc : DenseRange (fun a : A => π a ξ)) (hf : ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a)

/-- For a unital realization, the GNS unitary sends the canonical cyclic vector to `ξ`. -/
@[simp]
theorem hilbertGNSEquiv_hilbertCyclicVector :
    φ.hilbertGNSEquiv π ξ hcyc hf φ.hilbertCyclicVector = ξ := by
  simp [φ.hilbertCyclicVector_def]

/-- The inverse GNS unitary sends `ξ` to the canonical cyclic vector. -/
@[simp]
theorem hilbertGNSEquiv_symm_apply_self :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm ξ = φ.hilbertCyclicVector := by
  rw [LinearIsometryEquiv.symm_apply_eq, hilbertGNSEquiv_hilbertCyclicVector]

/-- The GNS unitary intertwines the GNS representation with `π`. -/
@[simp]
theorem hilbertGNSEquiv_boundedRepresentation (hA : ∀ a : A, Continuous (φ.leftMul a)) (a : A)
    (v : φ.HilbertGNS) :
    φ.hilbertGNSEquiv π ξ hcyc hf (φ.boundedRepresentation hA a v) =
      π a (φ.hilbertGNSEquiv π ξ hcyc hf v) := by
  rw [boundedRepresentation_apply, hilbertGNSEquiv_hilbertLeftMul]

/-- The inverse GNS unitary intertwines `π` with the GNS representation. -/
theorem hilbertGNSEquiv_symm_apply_apply_eq_boundedRepresentation
    (hA : ∀ a : A, Continuous (φ.leftMul a)) (a : A) (w : H) :
    (φ.hilbertGNSEquiv π ξ hcyc hf).symm (π a w) =
      φ.boundedRepresentation hA a ((φ.hilbertGNSEquiv π ξ hcyc hf).symm w) := by
  rw [boundedRepresentation_apply, hilbertGNSEquiv_symm_apply_apply]

include hcyc hf in
/-- **Uniqueness of the GNS representation.** A unital cyclic realization `(π, ξ)` of `φ` is
unitarily equivalent to the GNS representation of `φ`, through a unique unitary sending the
canonical cyclic vector to `ξ` and intertwining the two representations. -/
theorem existsUnique_hilbertGNSEquiv :
    ∃! U : φ.HilbertGNS ≃ₗᵢ[ℂ] H, U φ.hilbertCyclicVector = ξ ∧
      ∀ (a : A) (v : φ.HilbertGNS),
        U (φ.boundedRepresentation (φ.continuous_leftMul_of_inner_apply_eq π ξ hf) a v) =
          π a (U v) := by
  refine ⟨φ.hilbertGNSEquiv π ξ hcyc hf,
    ⟨by simp, φ.hilbertGNSEquiv_boundedRepresentation π ξ hcyc hf _⟩, ?_⟩
  rintro U ⟨hvec, hinter⟩
  refine φ.eq_hilbertGNSEquiv π ξ hcyc hf U fun a => ?_
  simpa [hvec] using hinter a φ.hilbertCyclicVector

end Unital

end TauCeti.StarPositiveFunctional
