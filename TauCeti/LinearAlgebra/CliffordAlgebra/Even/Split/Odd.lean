/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import TauCeti.RepresentationTheory.Spin.Polarization.CliffordAction
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Scaling
import TauCeti.RepresentationTheory.Spin.Structure

/-!
# The even Clifford algebra of the split odd form

Let `R` be a commutative ring, `q = TauCeti.splitEvenForm R n` the split form of rank `2n` and
`q ⊥ z²` the split form `TauCeti.splitOddForm R n` of rank `2n + 1`. The even Clifford algebra of
`q ⊥ z²` is the Clifford algebra of `-q` (`TauCeti.CliffordAlgebra.evenProdSMulSqEquiv`), and
`(φ, x) ↦ (-φ, x)` is an isometry from `-q` to `q`. So it is the endomorphism algebra of the Fock
module `⋀ Rⁿ` of `q`. Nothing is assumed of `2`.

## Main definitions

* `TauCeti.evenSplitOddFormEquivEnd`: the isomorphism from the even Clifford algebra of the split
  odd form to the endomorphism algebra of the Fock module, given on products of two vectors by
  `TauCeti.evenSplitOddFormEquivEnd_ι`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter V, §2, for the even Clifford
  algebra of `q ⊥ ⟨a⟩`.
-/

public section

open CliffordAlgebra Module

namespace TauCeti

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The split odd form `q ⊥ z²`, written with the unit coefficient `1`. -/
private def splitOddFormIsometryEquivProd :
    (splitOddForm R n).IsometryEquiv
      ((splitEvenForm R n).prod (((1 : Rˣ) : R) • QuadraticMap.sq)) :=
  { LinearEquiv.refl R _ with
    map_app' := fun x ↦ by simp [splitOddForm_eq_prod] }

/-- The isometry `(φ, x) ↦ (-φ, x)` from `-q` to `q`. -/
private def negSplitEvenFormIsometryEquiv :
    (-(↑(1 : Rˣ)⁻¹ : R) • splitEvenForm R n).IsometryEquiv (splitEvenForm R n) :=
  { LinearEquiv.prodCongr (LinearEquiv.neg R) (LinearEquiv.refl R _) with
    map_app' := fun x ↦ by simp }

/-- **The even Clifford algebra of the split odd form `q ⊥ z²` is the endomorphism algebra of the
Fock module** of the split even form `q`, over any commutative ring. -/
noncomputable def evenSplitOddFormEquivEnd :
    even (splitOddForm R n) ≃ₐ[R]
      Module.End R (ExteriorAlgebra R (splitEvenPolarization R n).W) :=
  (evenEquivOfIsometry (splitOddFormIsometryEquivProd R n)).trans
    ((CliffordAlgebra.evenProdSMulSqEquiv _ 1).trans
      ((equivOfIsometry (negSplitEvenFormIsometryEquiv R n)).trans
        ((splitEvenPolarization R n).cliffordEquivEndOfLineEqBot
          (splitEvenPolarization_line R n))))

/-- The isomorphism `TauCeti.evenSplitOddFormEquivEnd` on a product of two vectors `(φ, x, s)` and
`(ψ, y, t)`, in terms of the Clifford operators by which the vectors of `q` act on the Fock
module. -/
@[simp]
theorem evenSplitOddFormEquivEnd_ι (v w : SplitEvenSpace R n × R) :
    evenSplitOddFormEquivEnd R n ((even.ι (splitOddForm R n)).bilin v w) =
      -(((splitEvenPolarization R n).cliffordOperator (-v.1.1, v.1.2) + algebraMap R _ v.2) *
        ((splitEvenPolarization R n).cliffordOperator (-w.1.1, w.1.2) - algebraMap R _ w.2)) := by
  have h₁ (v : SplitEvenSpace R n × R) : splitOddFormIsometryEquivProd R n v = v := rfl
  have h₂ (v : SplitEvenSpace R n) :
      negSplitEvenFormIsometryEquiv R n v = (-v.1, v.2) := rfl
  rw [evenSplitOddFormEquivEnd, AlgEquiv.trans_apply, AlgEquiv.trans_apply, evenEquivOfIsometry_ι,
    h₁, h₁, CliffordAlgebra.evenProdSMulSqEquiv_ι, Units.val_one, neg_one_smul]
  simp only [AlgEquiv.trans_apply, map_neg, map_mul, map_add, map_sub, equivOfIsometry_ι, h₂,
    AlgEquiv.commutes, SpinPolarizationData.cliffordEquivEndOfLineEqBot_apply, spinAction_ι]

end TauCeti
