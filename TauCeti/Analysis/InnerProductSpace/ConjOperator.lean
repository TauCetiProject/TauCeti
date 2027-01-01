/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Isometry

import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Conjugating operators by a conjugate-linear isometric equivalence

For a conjugate-linear isometric equivalence `e : E ≃ₗᵢ⋆[𝕜] F`, the map `A ↦ e ∘ A ∘ e⁻¹` sends
`𝕜`-linear operators on `E` to `𝕜`-linear operators on `F`, because the two conjugate-linearities
cancel. As a map of operators it is itself a conjugate-linear isometric equivalence
(`LinearIsometryEquiv.conjOperator`); it is unital and multiplicative, and between Hilbert spaces
it commutes with adjoints. This is the conjugate-linear counterpart of Mathlib's
`LinearIsometryEquiv.conjStarAlgEquiv`. Examples are conjugation of operators by the coordinatewise
conjugation of an orthonormal basis and by the modular conjugation of a tracial GNS space.

Composing with the adjoint, which is also conjugate linear and reverses products, turns a
`⋆`-representation `π` of `A` on `E` into the *opposite representation* `b ↦ e π(b)⋆ e⁻¹` of
`Aᵐᵒᵖ` on `F`, which is `𝕜`-linear. For the real structure `J` of a spectral triple this is
the right action `b° = J π(b⋆) J⁻¹` of noncommutative geometry.

## Main definitions

* `LinearIsometryEquiv.conjOperator e`: the conjugate-linear isometric equivalence
  `A ↦ e ∘ A ∘ e⁻¹` of operator spaces.
* `LinearIsometryEquiv.oppositeRep e π`: the opposite representation `b ↦ e π(b)⋆ e⁻¹`, a unital
  `⋆`-algebra homomorphism `Aᵐᵒᵖ →⋆ₐ[𝕜] (F →L[𝕜] F)`.

* `LinearIsometryEquiv.fixedSubmodule e π`: the subspace where the two actions agree when `F = E`.
* `LinearIsometryEquiv.fixedStarSubalgebra e π hc`: the fixed elements as a star subalgebra
  when their represented actions commute pairwise.

## Main statements

* `LinearIsometryEquiv.conjOperator_symm`: the inverse of `conjOperator e` is conjugation by `e⁻¹`.
* `LinearIsometryEquiv.conjOperator_one`, `LinearIsometryEquiv.conjOperator_mul`: it is unital
  and multiplicative.
* `LinearIsometryEquiv.conjOperator_algebraMap`: it sends the scalar operator `c` to `conj c`.
* `LinearIsometryEquiv.conjOperator_star`: it commutes with adjoints.
* `LinearIsometryEquiv.spectrum_star_conjOperator` and
  `LinearIsometryEquiv.isStarNormal_star_conjOperator_iff` show that conjugation followed by
  taking the adjoint preserves the spectrum and normality.
* `LinearIsometryEquiv.commute_conjOperator_iff`: it preserves and reflects commutation.
* `LinearIsometryEquiv.fixedSubmodule_eq_top_iff`: every element is fixed exactly when
  `e π(a) e⁻¹ = π(a⋆)` for all `a`.
* `LinearIsometryEquiv.mul_mem_fixedSubmodule_iff`: the product of fixed elements is fixed
  exactly when their represented actions commute.
-/

public section

open scoped InnerProductSpace

namespace LinearIsometryEquiv

section Normed

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Conjugation of operators by a conjugate-linear isometric equivalence**, `A ↦ e ∘ A ∘ e⁻¹`.
The two conjugate-linearities of `e` and `e⁻¹` cancel, so `e ∘ A ∘ e⁻¹` is again `𝕜`-linear, and it
has the norm of `A` because `e` is isometric. As a map of operators it is conjugate linear. -/
noncomputable def conjOperator (e : E ≃ₗᵢ⋆[𝕜] F) : (E →L[𝕜] E) ≃ₗᵢ⋆[𝕜] (F →L[𝕜] F) :=
  { e.toContinuousLinearEquiv.arrowCongrSL e.toContinuousLinearEquiv with
    norm_map' A := (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp e _).trans
      (A.opNorm_comp_linearIsometryEquiv e.symm) }

variable (e : E ≃ₗᵢ⋆[𝕜] F)

/-- The operator `e ∘ A ∘ e⁻¹` acts by `x ↦ e (A (e⁻¹ x))`. -/
@[simp]
theorem conjOperator_apply (A : E →L[𝕜] E) (x : F) :
    e.conjOperator A x = e (A (e.symm x)) :=
  (rfl)

/-- The inverse of conjugation by `e` is conjugation by `e⁻¹`. -/
@[simp]
theorem conjOperator_symm : e.conjOperator.symm = e.symm.conjOperator :=
  (rfl)

/-- Conjugation by `e` fixes the identity operator. -/
@[simp]
theorem conjOperator_one : e.conjOperator 1 = 1 := by
  ext x
  simp

/-- Conjugation by `e` sends the scalar operator `c` to the scalar operator `conj c`. -/
@[simp]
theorem conjOperator_algebraMap (c : 𝕜) :
    e.conjOperator (algebraMap 𝕜 (E →L[𝕜] E) c) = algebraMap 𝕜 (F →L[𝕜] F) (starRingEnd 𝕜 c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
    conjOperator_one]

/-- Conjugation by `e` is multiplicative. -/
@[simp]
theorem conjOperator_mul (A B : E →L[𝕜] E) :
    e.conjOperator (A * B) = e.conjOperator A * e.conjOperator B := by
  ext x
  simp

/-- Conjugation by `e` preserves and reflects commutation of operators. -/
@[simp]
theorem commute_conjOperator_iff {A B : E →L[𝕜] E} :
    Commute (e.conjOperator A) (e.conjOperator B) ↔ Commute A B := by
  simp only [Commute, SemiconjBy, ← conjOperator_mul, e.conjOperator.injective.eq_iff]

end Normed

/-- Conjugation by a surjective conjugate-linear isometry followed by taking the adjoint
preserves the spectrum. Only the target needs a Hilbert space structure. -/
@[simp]
theorem spectrum_star_conjOperator {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (J : E ≃ₗᵢ⋆[𝕜] F) (P : E →L[𝕜] E) :
    spectrum 𝕜 (star (J.conjOperator P)) = spectrum 𝕜 P := by
  let e : (E →L[𝕜] E) ≃* (F →L[𝕜] F) :=
    { J.conjOperator.toEquiv with map_mul' := J.conjOperator_mul }
  rw [spectrum.map_star]
  ext z
  rw [Set.mem_star, spectrum.mem_iff, spectrum.mem_iff,
    ← MulEquiv.isUnit_map e (x := algebraMap 𝕜 (E →L[𝕜] E) z - P)]
  simp only [e, MulEquiv.coe_mk, LinearEquiv.coe_toEquiv, coe_toLinearEquiv, map_sub,
    conjOperator_algebraMap, starRingEnd_apply]

section InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]
  (e : E ≃ₗᵢ⋆[𝕜] F)

/-- Conjugation by `e` commutes with adjoints: `e A⋆ e⁻¹ = (e A e⁻¹)⋆`, because `e` reverses the
inner product. -/
@[simp]
theorem conjOperator_star (A : E →L[𝕜] E) :
    e.conjOperator (star A) = star (e.conjOperator A) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [conjOperator_apply, conjOperator_apply, ← e.apply_symm_apply v, e.inner_map_map_comm,
    ContinuousLinearMap.adjoint_inner_right, ← e.inner_map_map_comm, e.apply_symm_apply,
    e.symm_apply_apply]

/-- Conjugating by `e` and taking the adjoint preserves and reflects normality. -/
@[simp]
theorem isStarNormal_star_conjOperator_iff (P : E →L[𝕜] E) :
    IsStarNormal (star (e.conjOperator P)) ↔ IsStarNormal P := by
  rw [isStarNormal_iff, star_star, Commute.symm_iff, ← conjOperator_star,
    commute_conjOperator_iff, isStarNormal_iff]

variable {A : Type*} [Semiring A] [Algebra 𝕜 A] [Star A]

/-- The **opposite representation** `b ↦ e π(b)⋆ e⁻¹` of a `⋆`-representation `π` of `A` on `E`,
transported by the conjugate-linear isometric equivalence `e : E ≃ₗᵢ⋆[𝕜] F`. Taking adjoints and
conjugating by `e` are both conjugate linear and the adjoint reverses products, so this is a unital
`⋆`-algebra homomorphism out of the opposite algebra `Aᵐᵒᵖ`. -/
noncomputable def oppositeRep (π : A →⋆ₐ[𝕜] E →L[𝕜] E) : Aᵐᵒᵖ →⋆ₐ[𝕜] F →L[𝕜] F where
  toFun b := e.conjOperator (star (π b.unop))
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by simp [AlgHomClass.commutes, ← algebraMap_star_comm]
  map_star' b := by simp [map_star]

variable (π : A →⋆ₐ[𝕜] E →L[𝕜] E)

/-- The opposite representation is `b ↦ e π(b)⋆ e⁻¹`. -/
theorem oppositeRep_apply (b : Aᵐᵒᵖ) :
    e.oppositeRep π b = e.conjOperator (star (π b.unop)) :=
  (rfl)

/-- The opposite representation acts by `x ↦ e (π(b)⋆ (e⁻¹ x))`. -/
@[simp]
theorem oppositeRep_apply_apply (b : Aᵐᵒᵖ) (x : F) :
    e.oppositeRep π b x = e (star (π b.unop) (e.symm x)) :=
  (rfl)

end InnerProduct

open MulOpposite

variable {𝕜 E A : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Semiring A] [Algebra 𝕜 A] (e : E ≃ₗᵢ⋆[𝕜] E)

section Fixed

variable [Star A] (π : A →⋆ₐ[𝕜] E →L[𝕜] E)

/-- The subspace where the opposite action agrees with the representation. -/
noncomputable def fixedSubmodule : Submodule 𝕜 A :=
  LinearMap.eqLocus
    ((e.oppositeRep π).toAlgHom.toLinearMap.comp (opLinearEquiv 𝕜).toLinearMap)
    π.toAlgHom.toLinearMap

/-- An element is fixed exactly when its two actions coincide. -/
@[simp]
theorem mem_fixedSubmodule_iff {a : A} :
    a ∈ e.fixedSubmodule π ↔ e.oppositeRep π (op a) = π a :=
  LinearMap.mem_eqLocus

/-- An element `a` is fixed exactly when `e π(a) e⁻¹ = π(a⋆)`. -/
theorem mem_fixedSubmodule_iff_conjOperator {a : A} :
    a ∈ e.fixedSubmodule π ↔ e.conjOperator (π a) = π (star a) := by
  rw [mem_fixedSubmodule_iff, oppositeRep_apply, unop_op,
    conjOperator_star, map_star, star_eq_iff_star_eq, eq_comm]

/-- The antiunitary implements the involution exactly when every element is fixed. -/
theorem fixedSubmodule_eq_top_iff :
    e.fixedSubmodule π = ⊤ ↔ ∀ a, e.conjOperator (π a) = π (star a) := by
  rw [Submodule.eq_top_iff']
  exact forall_congr' fun _ ↦ e.mem_fixedSubmodule_iff_conjOperator π

variable {e π} {a b : A}

/-- Fixed elements are closed under the involution. -/
theorem star_mem_fixedSubmodule (ha : a ∈ e.fixedSubmodule π) : star a ∈ e.fixedSubmodule π := by
  rw [mem_fixedSubmodule_iff, op_star, map_star, (e.mem_fixedSubmodule_iff π).mp ha, map_star]

/-- The product of two fixed elements is fixed exactly when their represented actions commute. -/
theorem mul_mem_fixedSubmodule_iff (ha : a ∈ e.fixedSubmodule π) (hb : b ∈ e.fixedSubmodule π) :
    a * b ∈ e.fixedSubmodule π ↔ Commute (π a) (π b) := by
  rw [mem_fixedSubmodule_iff, op_mul, map_mul, map_mul, (e.mem_fixedSubmodule_iff π).mp ha,
    (e.mem_fixedSubmodule_iff π).mp hb]
  exact eq_comm

end Fixed

section Algebra

variable [StarRing A] [StarModule 𝕜 A]
  (π : A →⋆ₐ[𝕜] E →L[𝕜] E)
  (hc : ∀ a ∈ e.fixedSubmodule π, ∀ b ∈ e.fixedSubmodule π, Commute (π a) (π b))

/-- The fixed star subalgebra, assuming the actions of fixed elements commute pairwise. -/
noncomputable def fixedStarSubalgebra : StarSubalgebra 𝕜 A where
  toSubalgebra := (e.fixedSubmodule π).toSubalgebra (by simp) fun a b ha hb ↦
    (mul_mem_fixedSubmodule_iff ha hb).mpr (hc a ha b hb)
  star_mem' := star_mem_fixedSubmodule

@[simp]
theorem mem_fixedStarSubalgebra_iff {a : A} :
    a ∈ e.fixedStarSubalgebra π hc ↔ a ∈ e.fixedSubmodule π :=
  Iff.rfl

/-- Forgetting multiplication recovers the full space of fixed elements. -/
@[simp]
theorem fixedStarSubalgebra_toSubmodule :
    (e.fixedStarSubalgebra π hc).toSubalgebra.toSubmodule = e.fixedSubmodule π :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- The full fixed-algebra condition can be checked on the underlying fixed space. -/
@[simp]
theorem fixedStarSubalgebra_eq_top_iff :
    e.fixedStarSubalgebra π hc = ⊤ ↔ e.fixedSubmodule π = ⊤ := by
  rw [← StarSubalgebra.toSubalgebra_eq_top, ← Algebra.toSubmodule_eq_top,
    fixedStarSubalgebra_toSubmodule]

end Algebra

end LinearIsometryEquiv
