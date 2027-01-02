/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual

/-!
# The weight filtration of a dual representation

Let `l` be a cocharacter with coordinate map `H →ₐc[R] LaurentPolynomial R` for a Hopf algebra
`H`, and let `V` be a right `H`-comodule that is finite projective over `R`. The projection of the
dual of `V` onto weight `n` is the transpose of the projection of `V` onto weight `-n`
(`BialgHom.cocharacterWeightProj_dual`). A functional has weight `n` exactly when it vanishes on
the vectors of every weight other than `-n` (`BialgHom.mem_cocharacterWeightSpace_dual_iff`), and it
lies in the step `Fᵃ` of the dual exactly when it vanishes on the step `F^(1 - a)` of `V`
(`BialgHom.weightFiltration_dual`).

So weight `n` occurs in the dual exactly when weight `-n` occurs in `V`
(`BialgHom.cocharacterWeightSpace_dual_eq_bot_iff`).

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, proof of Lemma 4.2, for the filtration of a dual.
* `TauCeti.weightFiltration_dual_eq_dualAnnihilator_of_isInternal` is the formal precedent for
  `BialgHom.weightFiltration_dual`. It treats the increasing filtration by the integer eigenvalues
  of an element of a Lie algebra. The filtration here is decreasing.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V]
  [Comodule R H V] [Module.Finite R V] [Module.Projective R V]

attribute [local instance] Comodule.dual

/-- For a finite projective comodule `V` over a Hopf algebra, the projection of the dual of `V`
onto weight `n` is the transpose of the projection of `V` onto weight `-n`.

The `simp` lemma is the evaluated form `BialgHom.cocharacterWeightProj_dual_apply`. As a `simp`
lemma, this equality of maps would rewrite a projection before
`cocharacterWeightProj_cocharacterWeightProj_self` and `range_cocharacterWeightProj` apply. -/
theorem cocharacterWeightProj_dual (n : ℤ) :
    l.cocharacterWeightProj (Module.Dual R V) n = (l.cocharacterWeightProj V (-n)).dualMap := by
  rw [cocharacterWeightProj_def, cocharacterWeightProj_def, ofAdd_neg,
    convolutionAction_convPrecomp_monoidCoeff_dual]

variable {V} in
/-- The projection of a functional `φ` onto weight `n` in the dual of `V` sends a vector `v` to the
value of `φ` at the projection of `v` onto weight `-n`. -/
@[simp]
theorem cocharacterWeightProj_dual_apply (n : ℤ) (φ : Module.Dual R V) (v : V) :
    l.cocharacterWeightProj (Module.Dual R V) n φ v = φ (l.cocharacterWeightProj V (-n) v) := by
  rw [cocharacterWeightProj_dual, LinearMap.dualMap_apply]

variable {V} in
/-- For a finite projective comodule `V` over a Hopf algebra, a functional has weight `n` in the
dual of `V` if and only if it vanishes on every vector of `V` whose weight is different from
`-n`. -/
theorem mem_cocharacterWeightSpace_dual_iff {n : ℤ} {φ : Module.Dual R V} :
    φ ∈ l.cocharacterWeightSpace (Module.Dual R V) n ↔
      ∀ m ≠ -n, ∀ v ∈ l.cocharacterWeightSpace V m, φ v = 0 := by
  simp_rw [cocharacterWeightSpace_def, mem_weightSpace_dual_iff,
    Multiplicative.ofAdd.surjective.forall, ← ofAdd_neg, Multiplicative.ofAdd.injective.ne_iff]

/-- **The weights of the dual are the negatives of the weights.** The space of functionals of weight
`n` is zero if and only if the space of vectors of weight `-n` is zero. -/
theorem cocharacterWeightSpace_dual_eq_bot_iff {n : ℤ} :
    l.cocharacterWeightSpace (Module.Dual R V) n = ⊥ ↔ l.cocharacterWeightSpace V (-n) = ⊥ := by
  rw [cocharacterWeightSpace_def, cocharacterWeightSpace_def, weightSpace_dual_eq_bot_iff,
    ofAdd_neg]

/-- **The filtration of the dual.** For a finite projective comodule `V` over a Hopf algebra, the
step `Fᵃ` of the dual of `V` is the annihilator of the step `F^(1 - a)` of `V`. -/
@[simp]
theorem weightFiltration_dual (a : ℤ) :
    l.weightFiltration (Module.Dual R V) a = (l.weightFiltration V (1 - a)).dualAnnihilator := by
  ext φ
  -- The annihilator of the image of a projection is the kernel of its transpose.
  simp_rw [mem_weightFiltration_iff, cocharacterWeightProj_dual, weightFiltration_def,
    Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf, ← range_cocharacterWeightProj,
    ← LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.mem_ker]
  refine (Equiv.neg ℤ).forall_congr fun i ↦ ?_
  rw [Equiv.neg_apply, show i < a ↔ -i ≥ 1 - a by omega]

end BialgHom
