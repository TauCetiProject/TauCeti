/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Descent
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm
import TauCeti.Data.Fin.Rev
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Clifford elements commuting with every vector, over a commutative ring

Let `Q` be a quadratic form on a module `M` over a commutative ring `R`, with polar form `b_Q`, and
let `α = CliffordAlgebra.involute`. For `v ∈ M` and `x ∈ C(Q)`,
`ι(v) x - α(x) ι(v)` is the contraction of `x` by the linear form `b_Q(v, ·)`
(`CliffordAlgebra.contractLeft_polarBilin`). So `x` satisfies `α(x) ι(v) = ι(v) x` for every `v`
exactly when it is annihilated by these contractions.

If `Q` is nondegenerate (`QuadraticForm.IsDiscrNondegenerate`: the discriminant is a unit in even
rank, the half-discriminant in odd rank), this makes `x` a scalar in two cases, with no assumption
on `2` in the first:

* `x` is even, in which case the hypothesis is that `x` commutes with every vector
  (`QuadraticForm.IsDiscrNondegenerate.exists_eq_algebraMap_of_mem_even_of_commute`);
* the rank is even or `2` is regular, that is, not a zero divisor
  (`QuadraticForm.IsDiscrNondegenerate.exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul`).

Neither condition can be dropped: for `Q = z²` over `𝔽₂`, the odd element `ι(1)` of the commutative
algebra `C(Q)` satisfies the hypothesis and is not a scalar.

`TauCeti.LinearAlgebra.CliffordAlgebra.Basic` proves the case of a finite-dimensional space over a
field in which `2` is invertible directly, without the reduction to the split form.

## Proof

Over a faithfully flat algebra `Q` becomes the split form `Σ_{2i < l} x_i x_{l-1-i}` of
`TauCeti.QuadraticForm.splitForm`
(`QuadraticForm.IsDiscrNondegenerate.isFlatLocallySplit`), whose polar form represents every
coordinate form except the middle one in odd rank. If `x` is annihilated by the contractions with
the other coordinate forms, its contraction `y` with the middle one is annihilated by
the contractions with all of them, so `y` is a scalar
(`CliffordAlgebra.exists_eq_algebraMap_of_contractLeft_coord_eq_zero`).
When `x` is even, `y` is odd, hence zero. Being a scalar descends along injective algebra maps
(`CliffordAlgebra.exists_eq_algebraMap_of_baseChangeHom_eq_algebraMap`).

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.4, for Clifford algebras and
  Clifford groups of quadratic spaces over a ring.
-/

public section

namespace CliffordAlgebra

variable {R : Type*} [CommRing R]

/-! ### The split form -/

section Split

open TauCeti.QuadraticForm (splitForm polarBilin_splitForm_single)

variable {l : ℕ}

private theorem contractLeft_coord_eq_zero {x : CliffordAlgebra (splitForm R l)}
    (hx : ∀ v : Fin l → R, involute x * ι (splitForm R l) v = ι (splitForm R l) v * x) {i : Fin l}
    (hi : i ≠ i.rev) : contractLeft ((Pi.basisFun R (Fin l)).coord i) x = 0 := by
  have h : (splitForm R l).polarBilin (Pi.single i.rev 1) = (Pi.basisFun R (Fin l)).coord i := by
    rw [polarBilin_splitForm_single, Fin.rev_rev, ite_eq_right hi.symm]
  rw [← h, contractLeft_polarBilin_eq_zero_iff.mpr (hx _)]

private theorem two_smul_contractLeft_coord_eq_zero {x : CliffordAlgebra (splitForm R l)}
    (hx : ∀ v : Fin l → R, involute x * ι (splitForm R l) v = ι (splitForm R l) v * x) (i : Fin l) :
    (2 : R) • contractLeft ((Pi.basisFun R (Fin l)).coord i) x = 0 := by
  by_cases hi : i = i.rev
  · have h : (splitForm R l).polarBilin (Pi.single i 1) =
        (2 : R) • (Pi.basisFun R (Fin l)).coord i := by
      rw [polarBilin_splitForm_single, ite_eq_left hi]
    rw [← LinearMap.smul_apply, ← map_smul, ← h, contractLeft_polarBilin_eq_zero_iff.mpr (hx _)]
  · rw [contractLeft_coord_eq_zero hx hi, smul_zero]

private theorem exists_eq_algebraMap_of_splitForm {x : CliffordAlgebra (splitForm R l)}
    (h : x ∈ evenOdd (splitForm R l) 0 ∨ Even l ∨ IsRegular (2 : R))
    (hx : ∀ v : Fin l → R, involute x * ι (splitForm R l) v = ι (splitForm R l) v * x) :
    ∃ r, x = algebraMap R _ r := by
  refine exists_eq_algebraMap_of_contractLeft_coord_eq_zero (Pi.basisFun R (Fin l)) fun i ↦ ?_
  by_cases hi : i = i.rev
  · obtain h | h | h := h
    · -- the contraction `y` with the middle coordinate form is a scalar, and it is odd
      obtain ⟨r, hr⟩ : ∃ r, contractLeft ((Pi.basisFun R (Fin l)).coord i) x =
          algebraMap R _ r := by
        refine exists_eq_algebraMap_of_contractLeft_coord_eq_zero (Pi.basisFun R (Fin l)) fun j ↦ ?_
        by_cases hj : j = i
        · rw [hj, contractLeft_contractLeft]
        · have hj' : j ≠ j.rev := fun h' ↦ hj (Fin.eq_of_eq_rev_of_eq_rev h' hi)
          rw [contractLeft_comm, contractLeft_coord_eq_zero hx hj', map_zero, neg_zero]
      have hodd := contractLeft_mem_evenOdd ((Pi.basisFun R (Fin l)).coord i) h
      rw [hr] at hodd ⊢
      exact algebraMap_eq_zero_of_mem_evenOdd_one hodd
    · exact (Fin.ne_rev_of_even i h hi).elim
    · exact IsSMulRegular.right_eq_zero_of_smul
        (Module.Flat.isSMulRegular_of_nonZeroDivisors h.mem_nonZeroDivisors)
        (two_smul_contractLeft_coord_eq_zero hx i)
  · exact contractLeft_coord_eq_zero hx hi

end Split

end CliffordAlgebra

namespace QuadraticForm.IsDiscrNondegenerate

open CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

private theorem exists_eq_algebraMap (hQ : IsDiscrNondegenerate Q) {x : CliffordAlgebra Q}
    (h : x ∈ evenOdd Q 0 ∨ Even (Module.finrank R M) ∨ IsRegular (2 : R))
    (hx : ∀ v, involute x * ι Q v = ι Q v * x) : ∃ r, x = algebraMap R _ r := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (CliffordAlgebra Q)
    exact ⟨0, Subsingleton.elim _ _⟩
  have := hQ.free
  have := hQ.finite
  let b := Module.finBasis R M
  let e := Q.isometryEquivBasisRepr b
  obtain ⟨S, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp (hQ.of_equivalent ⟨e⟩).isFlatLocallySplit
  have hS : ∃ s, baseChangeHom _ S (equivOfIsometry e x) = algebraMap S _ s := by
    have h' : equivOfIsometry hP.isometryEquiv (baseChangeHom _ S (equivOfIsometry e x)) ∈
        evenOdd _ 0 ∨ Even (Module.finrank R M) ∨ IsRegular (2 : S) := by
      refine h.imp (fun h ↦ ?_) (Or.imp id fun h ↦ ?_)
      · rw [equivOfIsometry_apply, equivOfIsometry_apply]
        exact map_mem_evenOdd _ (baseChangeHom_mem_evenOdd (map_mem_evenOdd _ h))
      · have h' := IsSMulRegular.of_flat (S := S) h.left
        rw [map_ofNat] at h'
        exact isLeftRegular_iff_isRegular.mp h'
    obtain ⟨s, hs⟩ := exists_eq_algebraMap_of_splitForm h'
      fun _ ↦ (involute_equivOfIsometry_mul_ι_eq_ι_mul_iff _).mpr
        (involute_baseChangeHom_mul_ι_eq_ι_mul
          (fun _ ↦ (involute_equivOfIsometry_mul_ι_eq_ι_mul_iff e).mpr (hx _)) _)
    exact ⟨s, (equivOfIsometry hP.isometryEquiv).injective (by rw [hs, AlgEquiv.commutes])⟩
  obtain ⟨r, hr⟩ := exists_eq_algebraMap_of_baseChangeHom_eq_algebraMap S hS
  exact ⟨r, (equivOfIsometry e).injective (by rw [hr, AlgEquiv.commutes])⟩

/-- **An even Clifford element commuting with every vector is a scalar**, for a nondegenerate form
of any rank over any commutative ring. Nothing is assumed of `2`. -/
theorem exists_eq_algebraMap_of_mem_even_of_commute (hQ : IsDiscrNondegenerate Q)
    {x : CliffordAlgebra Q} (h : x ∈ even Q) (hx : ∀ v, Commute x (ι Q v)) :
    ∃ r, x = algebraMap R _ r := by
  refine hQ.exists_eq_algebraMap (.inl ?_) fun v ↦ ?_
  · rwa [← even_toSubmodule, Subalgebra.mem_toSubmodule]
  · rw [involute_eq_of_mem_even h, (hx v).eq]

/-- **A Clifford element with `α(x) ι(v) = ι(v) x` for every vector `v` is a scalar**, for a
nondegenerate form, when the rank is even or `2` is regular. -/
theorem exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul (hQ : IsDiscrNondegenerate Q)
    (h2 : Even (Module.finrank R M) ∨ IsRegular (2 : R)) {x : CliffordAlgebra Q}
    (hx : ∀ v, involute x * ι Q v = ι Q v * x) : ∃ r, x = algebraMap R _ r :=
  hQ.exists_eq_algebraMap (.inr h2) hx

end QuadraticForm.IsDiscrNondegenerate
