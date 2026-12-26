/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.OppositeAction
public import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# The fixed algebra of a real spectral triple

The elements with equal left and right actions form a complex subspace
`SpectralTriple.RealStructure.fixedSubmodule`. Since the right action reverses products,
two fixed elements have fixed product exactly when their left actions commute.
This gives `fixedStarSubalgebra` under precisely the pairwise commutation needed for closure.

Order zero implies this commutation and, for a faithful representation, places the fixed
algebra in the centre of the original algebra. For a real structure on a commutative
geometry one needs more: the fixed algebra should be the whole algebra. We characterize
this by the action of the antiunitary on the representation and compute its action on
Dirac commutators of fixed elements.

## References

* A. Connes, *Noncommutative geometry and reality*, J. Math. Phys. 36 (1995), 6194–6231.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.SpectralTriple.RealStructure

variable {A : Type*} [Semiring A] [Algebra ℂ A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ZMod 8}

section Fixed

variable [Star A] {S : SpectralTriple A H} (R : S.RealStructure n)

/-- The complex subspace where the opposite action agrees with the representation. -/
def fixedSubmodule : Submodule ℂ A :=
  LinearMap.eqLocus
    ((R.antiunitary.oppositeRep S.rep).toAlgHom.toLinearMap.comp (opLinearEquiv ℂ).toLinearMap)
    S.rep.toAlgHom.toLinearMap

/-- An element is fixed exactly when its two actions coincide. -/
@[simp]
theorem mem_fixedSubmodule_iff {a : A} :
    a ∈ R.fixedSubmodule ↔ R.antiunitary.oppositeRep S.rep (op a) = S.rep a :=
  LinearMap.mem_eqLocus

/-- In terms of the antiunitary, fixedness means `J π(a) J⁻¹ = π(a⋆)`. -/
theorem mem_fixedSubmodule_iff_conjOperator {a : A} :
    a ∈ R.fixedSubmodule ↔ R.antiunitary.conjOperator (S.rep a) = S.rep (star a) := by
  rw [mem_fixedSubmodule_iff, LinearIsometryEquiv.oppositeRep_apply, unop_op,
    LinearIsometryEquiv.conjOperator_star, map_star, star_eq_iff_star_eq, eq_comm]

/-- The antiunitary implements the involution exactly when every element is fixed. -/
theorem fixedSubmodule_eq_top_iff :
    R.fixedSubmodule = ⊤ ↔ ∀ a, R.antiunitary.conjOperator (S.rep a) = S.rep (star a) := by
  rw [Submodule.eq_top_iff']
  exact forall_congr' fun _ ↦ R.mem_fixedSubmodule_iff_conjOperator

variable {R} {a b : A}

/-- Fixed elements are closed under the involution. -/
theorem star_mem_fixedSubmodule (ha : a ∈ R.fixedSubmodule) : star a ∈ R.fixedSubmodule := by
  rw [mem_fixedSubmodule_iff, op_star, map_star, (R.mem_fixedSubmodule_iff.mp ha), map_star]

/-- The order reversal in the opposite action is the only obstruction to multiplication. -/
theorem mul_mem_fixedSubmodule_iff (ha : a ∈ R.fixedSubmodule) (hb : b ∈ R.fixedSubmodule) :
    a * b ∈ R.fixedSubmodule ↔ Commute (S.rep a) (S.rep b) := by
  rw [mem_fixedSubmodule_iff, op_mul, map_mul, map_mul, R.mem_fixedSubmodule_iff.mp ha,
    R.mem_fixedSubmodule_iff.mp hb]
  exact eq_comm

/-- Order zero supplies the commutation required for multiplication of fixed elements. -/
theorem OrderZero.commute_fixed (h : R.OrderZero) :
    ∀ a ∈ R.fixedSubmodule, ∀ b ∈ R.fixedSubmodule, Commute (S.rep a) (S.rep b) :=
  fun _ ha b _ ↦ h.commute (R.mem_fixedSubmodule_iff.mp ha) b

/-- On a fixed element the two bounded commutators agree. -/
theorem oppositeCommutator_eq_commutator (ha : a ∈ R.fixedSubmodule) :
    R.oppositeCommutator (op a) = S.commutator a := by
  have h := R.sylvesterEquation_oppositeRep (op a)
  rw [R.mem_fixedSubmodule_iff.mp ha] at h
  exact h.eq_of_dense (S.sylvesterEquation_commutator a) S.dense_domain

/-- Conjugation of a fixed element's commutator introduces the Dirac sign and the adjoint
on the algebra. For self-adjoint fixed elements only the sign remains. -/
theorem conjOperator_commutator_of_mem_fixedSubmodule (ha : a ∈ R.fixedSubmodule) :
    R.antiunitary.conjOperator (S.commutator a) = koSignOperator n • S.commutator (star a) := by
  rw [R.conjOperator_commutator, oppositeCommutator_eq_commutator (star_mem_fixedSubmodule ha)]

/-- When all elements are fixed, real first order is exactly the ordinary order-one condition. -/
theorem firstOrder_iff_of_fixedSubmodule_eq_top (h : R.fixedSubmodule = ⊤) :
    R.FirstOrder ↔ ∀ a b : A, Commute (S.commutator a) (S.rep b) := by
  have he (b : A) := (R.mem_fixedSubmodule_iff (a := b)).mp (h.symm ▸ Submodule.mem_top)
  rw [firstOrder_iff]
  exact forall_congr' fun a ↦ op_surjective.forall.trans (forall_congr' fun b ↦ by rw [he])

variable {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {T : SpectralTriple B K}

/-- Fixed elements correspond under an isomorphism of represented triples. -/
@[simp↓]
theorem mem_fixedSubmodule_map_iff (R : S.RealStructure n) (e : S.Iso T) (a : A) :
    e.starAlgEquiv a ∈ (R.map e).fixedSubmodule ↔ a ∈ R.fixedSubmodule := by
  have he := R.oppositeRep_map e (op a)
  rw [unop_op] at he
  rw [mem_fixedSubmodule_iff, mem_fixedSubmodule_iff, he, ← e.conjStarAlgEquiv_rep,
    (EquivLike.injective e.unitary.conjStarAlgEquiv).eq_iff]

/-- The full fixed-space condition is invariant under transport of the real structure. -/
@[simp]
theorem fixedSubmodule_map_eq_top_iff (R : S.RealStructure n) (e : S.Iso T) :
    (R.map e).fixedSubmodule = ⊤ ↔ R.fixedSubmodule = ⊤ := by
  rw [Submodule.eq_top_iff', Submodule.eq_top_iff', e.starAlgEquiv.surjective.forall]
  exact forall_congr' (R.mem_fixedSubmodule_map_iff e)

end Fixed

section Algebra

variable [StarRing A] [StarModule ℂ A] {S : SpectralTriple A H} (R : S.RealStructure n)
  (hc : ∀ a ∈ R.fixedSubmodule, ∀ b ∈ R.fixedSubmodule, Commute (S.rep a) (S.rep b))

/-- The fixed star subalgebra, assuming the actions of fixed elements commute pairwise. -/
def fixedStarSubalgebra : StarSubalgebra ℂ A where
  toSubalgebra := R.fixedSubmodule.toSubalgebra (by simp) fun a b ha hb ↦
    (mul_mem_fixedSubmodule_iff ha hb).mpr (hc a ha b hb)
  star_mem' := star_mem_fixedSubmodule

@[simp]
theorem mem_fixedStarSubalgebra_iff {a : A} :
    a ∈ R.fixedStarSubalgebra hc ↔ R.antiunitary.oppositeRep S.rep (op a) = S.rep a :=
  R.mem_fixedSubmodule_iff

/-- Forgetting multiplication recovers the full space of fixed elements. -/
@[simp]
theorem fixedStarSubalgebra_toSubmodule :
    (R.fixedStarSubalgebra hc).toSubalgebra.toSubmodule = R.fixedSubmodule :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- The full fixed-algebra condition can be checked on the underlying fixed space. -/
@[simp]
theorem fixedStarSubalgebra_eq_top_iff :
    R.fixedStarSubalgebra hc = ⊤ ↔ R.fixedSubmodule = ⊤ := by
  rw [← StarSubalgebra.toSubalgebra_eq_top, ← Algebra.toSubmodule_eq_top,
    fixedStarSubalgebra_toSubmodule]

/-- Order zero gives centrality in the original algebra when the representation is faithful. -/
theorem fixedStarSubalgebra_le_center (h : R.OrderZero) (hπ : Function.Injective S.rep) :
    (R.fixedStarSubalgebra h.commute_fixed).toSubalgebra ≤ Subalgebra.center ℂ A := by
  intro a ha
  rw [StarSubalgebra.mem_toSubalgebra, mem_fixedStarSubalgebra_iff] at ha
  exact Subalgebra.mem_center_iff.mpr fun b ↦ (commute_map_iff hπ).mp (h.commute ha b).symm

end Algebra

end TauCeti.SpectralTriple.RealStructure
