/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.OppositeAction

/-!
# The fixed algebra of a real spectral triple

The elements with equal left and right actions form a complex subspace
`LinearIsometryEquiv.fixedSubmodule`. Since the right action reverses products,
two fixed elements have fixed product exactly when their left actions commute.
This gives `fixedStarSubalgebra` under precisely the pairwise commutation needed for closure.

Order zero implies this commutation and, for a faithful representation, places the fixed
algebra in the centre of the original algebra. For a real structure on a commutative
geometry the fixed algebra should be the whole algebra. In
`TauCeti.Analysis.InnerProductSpace.ConjOperator`, `LinearIsometryEquiv.fixedSubmodule_eq_top_iff`
characterizes this condition by the action of the antiunitary on the representation.

Here we compute the action of the antiunitary on Dirac commutators of fixed elements.
When every element is fixed, `firstOrder_iff_of_fixedSubmodule_eq_top` identifies real first
order with the ordinary order-one condition. Isomorphisms of spectral triples preserve and
reflect both fixedness of individual elements (`mem_fixedSubmodule_map_iff`) and fixedness
of the whole algebra (`fixedSubmodule_map_eq_top_iff`).

## References

* A. Connes, *Noncommutative geometry and reality*, J. Math. Phys. 36 (1995), 6194–6231.
-/

public section

noncomputable section

open MulOpposite LinearIsometryEquiv

namespace TauCeti.SpectralTriple.RealStructure

variable {A : Type*} [Semiring A] [Algebra ℂ A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ZMod 8}

section Fixed

variable [Star A] {S : SpectralTriple A H} {R : S.RealStructure n} {a : A}

/-- Order zero supplies the commutation required for multiplication of fixed elements. -/
theorem OrderZero.commute_fixed (h : R.OrderZero) :
    ∀ a ∈ R.antiunitary.fixedSubmodule S.rep, ∀ b ∈ R.antiunitary.fixedSubmodule S.rep,
      Commute (S.rep a) (S.rep b) :=
  fun _ ha b _ ↦ h.commute ((R.antiunitary.mem_fixedSubmodule_iff S.rep).mp ha) b

/-- On a fixed element the two bounded commutators agree. -/
theorem oppositeCommutator_eq_commutator (ha : a ∈ R.antiunitary.fixedSubmodule S.rep) :
    R.oppositeCommutator (op a) = S.commutator a := by
  have h := R.sylvesterEquation_oppositeRep (op a)
  rw [(R.antiunitary.mem_fixedSubmodule_iff S.rep).mp ha] at h
  exact h.eq_of_dense (S.sylvesterEquation_commutator a) S.dense_domain

/-- Conjugation of a fixed element's commutator introduces the Dirac sign and the adjoint
on the algebra. For self-adjoint fixed elements only the sign remains. -/
theorem conjOperator_commutator_of_mem_fixedSubmodule
    (ha : a ∈ R.antiunitary.fixedSubmodule S.rep) :
    R.antiunitary.conjOperator (S.commutator a) = koSignOperator n • S.commutator (star a) := by
  rw [R.conjOperator_commutator, oppositeCommutator_eq_commutator (star_mem_fixedSubmodule ha)]

/-- When all elements are fixed, real first order is exactly the ordinary order-one condition. -/
theorem firstOrder_iff_of_fixedSubmodule_eq_top (h : R.antiunitary.fixedSubmodule S.rep = ⊤) :
    R.FirstOrder ↔ ∀ a b : A, Commute (S.commutator a) (S.rep b) := by
  have he (b : A) :=
    (R.antiunitary.mem_fixedSubmodule_iff S.rep (a := b)).mp (h.symm ▸ Submodule.mem_top)
  rw [firstOrder_iff]
  exact forall_congr' fun a ↦ op_surjective.forall.trans (forall_congr' fun b ↦ by rw [he])

variable {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {T : SpectralTriple B K}

/-- Fixed elements correspond under an isomorphism of represented triples. -/
@[simp↓]
theorem mem_fixedSubmodule_map_iff (R : S.RealStructure n) (e : S.Iso T) (a : A) :
    e.starAlgEquiv a ∈ (R.map e).antiunitary.fixedSubmodule T.rep ↔
      a ∈ R.antiunitary.fixedSubmodule S.rep := by
  have he := R.oppositeRep_map e (op a)
  rw [unop_op] at he
  rw [mem_fixedSubmodule_iff, mem_fixedSubmodule_iff, he, ← e.conjStarAlgEquiv_rep,
    (EquivLike.injective e.unitary.conjStarAlgEquiv).eq_iff]

/-- The full fixed-space condition is invariant under transport of the real structure. -/
@[simp]
theorem fixedSubmodule_map_eq_top_iff (R : S.RealStructure n) (e : S.Iso T) :
    (R.map e).antiunitary.fixedSubmodule T.rep = ⊤ ↔ R.antiunitary.fixedSubmodule S.rep = ⊤ := by
  rw [Submodule.eq_top_iff', Submodule.eq_top_iff', e.starAlgEquiv.surjective.forall]
  exact forall_congr' (R.mem_fixedSubmodule_map_iff e)

end Fixed

section Algebra

variable [StarRing A] [StarModule ℂ A] {S : SpectralTriple A H} (R : S.RealStructure n)

/-- Order zero gives centrality in the original algebra when the representation is faithful. -/
theorem fixedStarSubalgebra_le_center (h : R.OrderZero) (hπ : Function.Injective S.rep) :
    (R.antiunitary.fixedStarSubalgebra S.rep h.commute_fixed).toSubalgebra ≤
      Subalgebra.center ℂ A := by
  intro a ha
  rw [StarSubalgebra.mem_toSubalgebra, mem_fixedStarSubalgebra_iff,
    mem_fixedSubmodule_iff] at ha
  exact Subalgebra.mem_center_iff.mpr fun b ↦ (commute_map_iff hπ).mp (h.commute ha b).symm

end Algebra

end TauCeti.SpectralTriple.RealStructure
