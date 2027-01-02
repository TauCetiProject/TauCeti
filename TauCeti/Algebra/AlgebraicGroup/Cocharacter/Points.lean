/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.Order.SupIndep

/-!
# Point actions on cocharacter weights

Let `l` be a cocharacter of an affine monoid over a commutative semiring. Its generic point
`l(T)` acts on the weight space of weight `n` by multiplication by `Tⁿ`
(`BialgHom.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace`). Conversely, over a domain,
a vector `v` whose line is stable under `l(T)`, and on which some functional does not vanish, is a
weight vector
(`BialgHom.exists_mem_cocharacterWeightSpace_of_endOfPoint_genericPoint_eq`). On an arbitrary
vector, taking the coefficient of `Tʲ` after applying `l(T)` to `a Tᵏ ⊗ v` gives
`a ⊗ pⱼ₋ₖ(v)`, where `pⱼ₋ₖ` is the weight projection
(`BialgHom.rTensor_coeff_endOfPoint_genericPoint_tmul`).
If each weight space of `l` on a representation lies in the weight space of `l'` of the same
weight, the two cocharacters act identically at every unit of every scalar extension
(`BialgHom.endOfPoint_pointsHom_eq_of_cocharacterWeightSpace_le`). In particular their generic
points act in the same way
(`BialgHom.endOfPoint_genericPoint_eq_of_forall_cocharacterWeightSpace_le`). If this holds on every
finite representation, and the coordinate ring is projective over the base, then `l = l'`
(`BialgHom.eq_of_forall_cocharacterWeightSpace_le`). In particular a cocharacter without nonzero
weights is trivial (`BialgHom.eq_trivialCocharacter_of_forall_cocharacterWeightSpace_eq_bot`).

The opposite cocharacter `l⁻¹` has the same weight spaces with the opposite weights
(`BialgHom.cocharacterWeightSpace_oppositeCocharacter`), and hence the same weight projections
(`BialgHom.cocharacterWeightProj_oppositeCocharacter`). A nonzero vector has a highest weight
(`BialgHom.exists_cocharacterWeightProj_ne_zero_and_forall_gt`). A representation is the direct sum
of its weight-zero space, of the part of positive weight for `l` and of that for `l⁻¹`
(`BialgHom.isCompl_cocharacterWeightSpace_zero`,
`BialgHom.disjoint_weightFiltration_oppositeCocharacter`).

The generic point `l(T⁻¹)` of the opposite cocharacter acts on a vector of weight `n` by
multiplication by `T⁻ⁿ`
(`BialgHom.endOfPoint_genericPoint_oppositeCocharacter_tmul_of_mem_cocharacterWeightSpace`).
For a second cocharacter `l'`, the coefficient of `Tⁿ` in the ratio `l'(T) l(T⁻¹)` therefore sends a
vector of weight `i` for `l` to its component of weight `i + n` for `l'`
(`BialgHom.rTensor_coeff_endOfPoint_genericPoint_mul_oppositeCocharacter_tmul`). Hence the weight
filtration of `l` on a representation is contained step by step in that of `l'` exactly when the
coefficients of the ratio of negative degree act on it by zero
(`BialgHom.forall_weightFiltration_le_iff`). If the ratio extends over `T = 0`, its value there
projects a vector of weight `i` for `l` to weight `i` for `l'`
(`BialgHom.endOfPoint_evalZeroPoint_tmul_of_mem_cocharacterWeightSpace`).

For a Hopf algebra, `l(T⁻¹)` is the inverse `l(T)⁻¹`. Thus the conjugate of a point `g` acts on a
vector of weight `n` by applying `l(T) g` after multiplication by `T⁻ⁿ`
(`BialgHom.endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace`).
The coefficient formula then computes the action of conjugation on each weight component.
The value `l(s)` at a unit `s` of an algebra acts on a vector of weight `m` by `s ^ m`
(`BialgHom.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace`, and
`BialgHom.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace` over the base), so it
multiplies a functional of the component of weight `m` by `s ^ m`
(`BialgHom.baseChange_comp_cocharacterWeightProj_endOfPoint_pointsHom`). If `s`
has infinite order in a domain, the weight space of weight `m` on a torsion-free representation is
the whole eigenspace of `l(s)` for `s ^ m`
(`BialgHom.cocharacterWeightSpace_eq_eigenspace_pointsHom`). So
`g l(s)` acts on such a vector as `s ^ m` times `g`
(`BialgHom.basePointsRepresentation_mul_pointsHom_of_mem_cocharacterWeightSpace`).
For a cocharacter over a scalar extension `L` and a point `p` with values in `L` that is the value
`l(u)`, this describes the action of `p` on the weight vectors in the scalar extension of a
representation (`TauCeti.Comodule.endOfPoint_eq_zpow_smul_of_mem_cocharacterWeightSpace`).

On a vector `v` of weight `n`, the coefficient of `Tʲ` in the action of the conjugate
`l(T) g l(T)⁻¹` is the component of `g · v` of weight `n + j`
(`BialgHom.rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace`). So a
formula for these coefficients gives one for the component
(`BialgHom.baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq`). Pairing with a
functional gives the coefficients of the conjugate on a matrix coefficient of `v`
(`BialgHom.coeff_conjugate_matrixCoefficient_of_mem_cocharacterWeightSpace`).

On the coordinate ring of the group, right translation by `l(T)` multiplies a function of weight `n`
by `Tⁿ` (`BialgHom.mul_genericPoint_ofConv_of_mem_cocharacterWeightSpace`). Comparing the lowest
weights shows that for a polynomial family `F(T)` of points, a function that vanishes at `F(T) l(T)`
is zero as soon as `F(0)` has this property
(`BialgHom.ofPolyPoint_mul_genericPoint_ofConv_injective`).
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

/-- The vectors of weight `n` for the opposite cocharacter are those of weight `-n` for the
original one. -/
@[simp]
theorem cocharacterWeightSpace_oppositeCocharacter {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (n : ℤ) :
    l.oppositeCocharacter.cocharacterWeightSpace V n = l.cocharacterWeightSpace V (-n) := by
  have hle (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) :
      l.cocharacterWeightSpace V n ≤ l.oppositeCocharacter.cocharacterWeightSpace V (-n) := by
    intro v hv
    have h : l.oppositeCocharacter.toLinearMap =
        LaurentPolynomial.invert.toLinearMap ∘ₗ l.toLinearMap := by
      ext x : 1
      simp
    rw [mem_cocharacterWeightSpace, ← LinearMap.lTensor_def] at hv ⊢
    rw [h, LinearMap.lTensor_comp_apply, hv]
    simp
  refine le_antisymm ?_ (by simpa using hle l (-n))
  simpa using hle l.oppositeCocharacter n

/-- The projection onto weight `n` for the opposite cocharacter is the projection onto weight `-n`
for the original one. -/
@[simp]
theorem cocharacterWeightProj_oppositeCocharacter {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (n : ℤ) :
    l.oppositeCocharacter.cocharacterWeightProj V n = l.cocharacterWeightProj V (-n) := by
  ext v
  have hv : v ∈ ⨆ i, l.cocharacterWeightSpace V i := by simp
  induction hv using Submodule.iSup_induction' with
  | mem i v hv =>
    have hv' : v ∈ l.oppositeCocharacter.cocharacterWeightSpace V (-i) := by simpa using hv
    by_cases h : n = -i
    · subst h
      rw [cocharacterWeightProj_of_mem _ hv', neg_neg, cocharacterWeightProj_of_mem _ hv]
    · rw [cocharacterWeightProj_of_mem_of_ne _ h hv',
        cocharacterWeightProj_of_mem_of_ne _ (by lia) hv]
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

/-- **A nonzero vector has a highest weight**: a weight `n` at which its component is nonzero, such
that its components of weights above `n` vanish. -/
theorem exists_cocharacterWeightProj_ne_zero_and_forall_gt {R H : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) {V : Type*} [AddCommMonoid V]
    [Module R V] [Comodule R H V] {v : V} (hv : v ≠ 0) :
    ∃ n, l.cocharacterWeightProj V n v ≠ 0 ∧ ∀ i > n, l.cocharacterWeightProj V i v = 0 := by
  obtain ⟨n, hn, hmem⟩ :=
    l.oppositeCocharacter.exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration hv
  refine ⟨-n, by simpa using hn, fun i hi ↦ ?_⟩
  simpa using l.oppositeCocharacter.mem_weightFiltration_iff.mp hmem (-i) (by lia)

/-- The sum of the weight spaces of weight at least `a` meets the sum of those of weight at most
`-b` in zero if `0 < a + b`. -/
theorem disjoint_weightFiltration_oppositeCocharacter {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] {a b : ℤ} (hab : 0 < a + b) :
    Disjoint (l.weightFiltration V a) (l.oppositeCocharacter.weightFiltration V b) := by
  refine Submodule.disjoint_def.mpr fun v hv hv' ↦ by_contra fun hv₀ ↦ ?_
  obtain ⟨n, hn, -⟩ := l.exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration hv₀
  rcases lt_or_ge n a with h | h
  · exact hn (l.mem_weightFiltration_iff.mp hv n h)
  · exact hn (by simpa using l.oppositeCocharacter.mem_weightFiltration_iff.mp hv' (-n) (by lia))

/-- The weight-zero space is a complement of the sum of the other weight spaces, written as the sum
of the spaces of positive weight and of those of negative weight. -/
theorem isCompl_cocharacterWeightSpace_zero {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] :
    IsCompl (l.cocharacterWeightSpace V 0)
      (l.weightFiltration V 1 ⊔ l.oppositeCocharacter.weightFiltration V 1) := by
  convert (l.isInternal_cocharacterWeightSpace V).submodule_iSupIndep.isCompl_biSup_ne
    (l.iSup_cocharacterWeightSpace_eq_top V) 0 using 1
  simp only [weightFiltration_def, cocharacterWeightSpace_oppositeCocharacter]
  refine le_antisymm (sup_le (iSup₂_le fun n hn ↦ le_iSup₂_of_le n (by lia) le_rfl)
    (iSup₂_le fun n hn ↦ le_iSup₂_of_le (-n) (by lia) le_rfl)) (iSup₂_le fun n hn ↦ ?_)
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact le_sup_of_le_right (le_iSup₂_of_le (-n) (by lia) (by rw [neg_neg]))
  · exact le_sup_of_le_left (le_iSup₂_of_le n (by lia) le_rfl)

/-- Every vector has weight `0` for the trivial cocharacter. -/
@[simp]
theorem cocharacterWeightSpace_trivialCocharacter_zero {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V] :
    (trivialCocharacter R H).cocharacterWeightSpace V 0 = ⊤ := by
  classical
  rw [cocharacterWeightSpace_def, trivialCocharacter_def, comp_unitBialgHom_comp_counitBialgHom,
    DiagonalizableGroup.weightSpace_unitBialgHom_comp_counitBialgHom, ofAdd_zero, ite_eq_left rfl]

/-- The trivial cocharacter has no nonzero weights. -/
@[simp]
theorem cocharacterWeightSpace_trivialCocharacter_of_ne_zero {R H : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V] {n : ℤ}
    (hn : n ≠ 0) : (trivialCocharacter R H).cocharacterWeightSpace V n = ⊥ :=
  cocharacterWeightSpace_eq_bot_of_eq_top _ (cocharacterWeightSpace_trivialCocharacter_zero V) hn

section GenericPoint

variable {R H V : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The point `l(s)` with values in `A`, for a unit `s` of `A`, multiplies a vector of weight `m` by
`s ^ m`. -/
theorem endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) {A : Type*} [CommSemiring A] [Algebra R A] (s : Aˣ) (a : A)
    {m : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V m) :
    Comodule.endOfPoint V (pointsHom A l s).ofConv (a ⊗ₜ[R] v) =
      (a * ((s ^ m : Aˣ) : A)) ⊗ₜ[R] v := by
  rw [pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv,
    l.endOfPoint_tmul_of_mem_cocharacterWeightSpace _ a hv, laurentEval_T]

/-- A functional that factors through the projection onto weight `n` is multiplied by `s ^ n` under
the action of the value `l(s)` at a unit `s`. -/
theorem baseChange_comp_cocharacterWeightProj_endOfPoint_pointsHom
    (l : H →ₐc[R] LaurentPolynomial R) {A : Type*} [CommSemiring A] [Algebra R A]
    (φ : Module.Dual R V) (n : ℤ) (s : Aˣ) (x : A ⊗[R] V) :
    Module.Dual.baseChange A (φ ∘ₗ l.cocharacterWeightProj V n)
        (Comodule.endOfPoint V (pointsHom A l s).ofConv x) =
      ((s ^ n : Aˣ) : A) * Module.Dual.baseChange A (φ ∘ₗ l.cocharacterWeightProj V n) x := by
  induction x with
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul a v =>
    have hv : v ∈ ⨆ i, l.cocharacterWeightSpace V i := by simp
    induction hv using Submodule.iSup_induction' with
    | mem i v hv =>
      rw [l.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace _ _ hv]
      by_cases h : n = i
      · subst h
        simp [mul_comm]
      · simp [cocharacterWeightProj_of_mem_of_ne _ h hv]
    | zero => simp
    | add v w _ _ hv hw => simp only [TensorProduct.tmul_add, map_add, mul_add, hv, hw]

/-- If every weight vector for `l` has the same weight for `l'`, the two cocharacters
act identically on scalar extensions of the comodule, at every unit of the new algebra. -/
theorem endOfPoint_pointsHom_eq_of_cocharacterWeightSpace_le
    {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V)
    {A : Type*} [CommSemiring A] [Algebra R A] (u : Aˣ) :
    Comodule.endOfPoint V (pointsHom A l u).ofConv =
      Comodule.endOfPoint V (pointsHom A l' u).ofConv := by
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
  refine Submodule.hom_ext_of_iSup_eq_top (l.iSup_cocharacterWeightSpace_eq_top V) fun m x hx ↦ ?_
  exact (l.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace u 1 hx).trans
    (l'.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace u 1 (h m hx)).symm

/-- **The generic point of a cocharacter acts on a weight vector by a power of the parameter.**
The point `l(T)` with values in `A[T, T⁻¹]` multiplies a vector of weight `n` by `Tⁿ`. -/
theorem endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (a : LaurentPolynomial A) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (genericPoint A l).ofConv (a ⊗ₜ[R] v) =
      (a * LaurentPolynomial.T n) ⊗ₜ[R] v := by
  rw [genericPoint_ofConv, l.endOfPoint_tmul_of_mem_cocharacterWeightSpace _ a hv,
    LaurentPolynomial.mapAlgHom_T]

/-- If every weight space of `l` on a representation lies in the weight space of `l'` of the same
weight, then the generic points of `l` and `l'` act in the same way on this representation. -/
theorem endOfPoint_genericPoint_eq_of_forall_cocharacterWeightSpace_le
    {l l' : H →ₐc[R] LaurentPolynomial R} (A : Type*) [CommSemiring A] [Algebra R A]
    (h : ∀ n, l.cocharacterWeightSpace V n ≤ l'.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (genericPoint A l).ofConv =
      Comodule.endOfPoint V (genericPoint A l').ofConv := by
  rw [genericPoint_eq_pointsHom, genericPoint_eq_pointsHom]
  exact endOfPoint_pointsHom_eq_of_cocharacterWeightSpace_le h _

universe u v in
/-- **A cocharacter is determined by its weight spaces in the finite representations.** Let `H` be
projective over `R`, for example over a field. If on every finite representation each weight space
of `l` lies in the weight space of `l'` of the same weight, then `l = l'`. No faithful
representation is needed. -/
theorem eq_of_forall_cocharacterWeightSpace_le {R : Type u} {H : Type v} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Module.Projective R H] {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ (M : FGComoduleCat.{u, v, v} R H) (n : ℤ),
      l.cocharacterWeightSpace M n ≤ l'.cocharacterWeightSpace M n) : l = l' := by
  refine genericPoint_injective (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := R) x
  exact Comodule.eqOn_matrixCoefficientSubalgebra_of_endOfPoint_eq _ _
    (endOfPoint_genericPoint_eq_of_forall_cocharacterWeightSpace_le R (h M))
    (Comodule.matrixCoefficient_mem_subalgebra φ m)

universe u v in
/-- **A cocharacter without nonzero weights is trivial.** Let `H` be projective over `R`, for
example over a field. If `l` has no nonzero weights on the finite representations, then `l` is the
trivial cocharacter. -/
theorem eq_trivialCocharacter_of_forall_cocharacterWeightSpace_eq_bot {R : Type u} {H : Type v}
    [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Projective R H]
    {l : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ (M : FGComoduleCat.{u, v, v} R H) (n : ℤ), n ≠ 0 → l.cocharacterWeightSpace M n = ⊥) :
    l = trivialCocharacter R H :=
  eq_of_forall_cocharacterWeightSpace_le fun M n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [h M n hn]

/-- **The coefficients of the action of the generic point.** For a vector `v`, the coefficient of
`Tʲ` in `l(T) · (a Tᵏ ⊗ v)` is `a ⊗ p(v)`, with `p` the projection onto the weight space of weight
`j - k`. -/
theorem rTensor_coeff_endOfPoint_genericPoint_tmul (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (a : A) (k j : ℤ) (v : V) :
    (LaurentPolynomial.lcoeff R j).rTensor V
        (Comodule.endOfPoint V (genericPoint A l).ofConv
          ((LaurentPolynomial.C a * LaurentPolynomial.T k) ⊗ₜ[R] v)) =
      a ⊗ₜ[R] l.cocharacterWeightProj V (j - k) v := by
  have hv : v ∈ ⨆ i, l.cocharacterWeightSpace V i := by simp
  induction hv using Submodule.iSup_induction' with
  | mem m v hv =>
    rw [l.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace _ hv,
      LinearMap.rTensor_tmul, mul_assoc, ← LaurentPolynomial.T_add]
    by_cases hm : j - k = m
    · subst hm
      simp [l.cocharacterWeightProj_of_mem hv]
    · rw [l.cocharacterWeightProj_of_mem_of_ne hm hv, TensorProduct.tmul_zero]
      have hkm : j ≠ k + m := by omega
      simp [hkm]
  | zero => simp
  | add v w _ _ hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]

/-- The generic point `l(T⁻¹)` of the opposite cocharacter multiplies a vector of weight `n` for `l`
by `T⁻ⁿ`. -/
theorem endOfPoint_genericPoint_oppositeCocharacter_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (a : LaurentPolynomial A) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (genericPoint A l.oppositeCocharacter).ofConv (a ⊗ₜ[R] v) =
      (a * LaurentPolynomial.T (-n)) ⊗ₜ[R] v := by
  apply l.oppositeCocharacter.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace
  simpa only [cocharacterWeightSpace_oppositeCocharacter, neg_neg] using hv

/-- **The coefficients of the ratio of two generic points.** On `a ⊗ v`, with `v` of weight `i` for
`l`, the coefficient of `Tⁿ` in the action of `l'(T) l(T⁻¹)` is `a ⊗ p(v)`, with `p` the projection
onto the weight space of weight `i + n` for `l'`. -/
theorem rTensor_coeff_endOfPoint_genericPoint_mul_oppositeCocharacter_tmul
    (l l' : H →ₐc[R] LaurentPolynomial R) {A : Type*} [CommSemiring A] [Algebra R A] (a : A)
    {i : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V i) (n : ℤ) :
    (LaurentPolynomial.lcoeff R n).rTensor V
        (Comodule.endOfPoint V (genericPoint A l' * genericPoint A l.oppositeCocharacter).ofConv
          (LaurentPolynomial.C a ⊗ₜ[R] v)) =
      a ⊗ₜ[R] l'.cocharacterWeightProj V (i + n) v := by
  rw [Comodule.endOfPoint_convMul, LinearMap.comp_apply,
    l.endOfPoint_genericPoint_oppositeCocharacter_tmul_of_mem_cocharacterWeightSpace _ hv,
    l'.rTensor_coeff_endOfPoint_genericPoint_tmul, sub_neg_eq_add, add_comm n i]

/-- The coefficient of `Tⁿ` in the ratio `l'(T) l(T⁻¹)`, as a functional on `H`, sends a vector `v`
of weight `i` for `l` to the component of `v` of weight `i + n` for `l'`. -/
theorem coactComponent_coeff_genericPoint_mul_oppositeCocharacter_of_mem_cocharacterWeightSpace
    (l l' : H →ₐc[R] LaurentPolynomial R) {i : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V i)
    (n : ℤ) :
    Comodule.coactComponent (LaurentPolynomial.lcoeff R n ∘ₗ
        (genericPoint R l' * genericPoint R l.oppositeCocharacter).ofConv.toLinearMap) v =
      l'.cocharacterWeightProj V (i + n) v := by
  set p := genericPoint R l' * genericPoint R l.oppositeCocharacter
  calc Comodule.coactComponent (LaurentPolynomial.lcoeff R n ∘ₗ p.ofConv.toLinearMap) v
      = LinearMap.tensorComponent (LaurentPolynomial.lcoeff R n)
          (p.ofConv.toLinearMap.lTensor V (Comodule.coact v)) := by
        rw [Comodule.coactComponent_apply, LinearMap.tensorComponent_lTensor]
    _ = TensorProduct.lid R V ((LaurentPolynomial.lcoeff R n).rTensor V
          (Comodule.endOfPoint V p.ofConv (LaurentPolynomial.C 1 ⊗ₜ[R] v))) := by
        simp only [map_one, Comodule.endOfPoint_tmul, one_smul, LinearMap.rTensor_comm,
          TensorProduct.lid_comm, LinearMap.tensorComponent_def, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
    _ = l'.cocharacterWeightProj V (i + n) v := by
        rw [l.rTensor_coeff_endOfPoint_genericPoint_mul_oppositeCocharacter_tmul l' 1 hv,
          TensorProduct.lid_tmul, one_smul]

/-- **Comparing weight filtrations by coefficients.** On a representation `V`, every step of the
filtration of `l` lies in the corresponding step for `l'` exactly when the coefficients of negative
degree of `l'(T) l(T⁻¹)` act on `V` by zero. -/
theorem forall_weightFiltration_le_iff (l l' : H →ₐc[R] LaurentPolynomial R)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V] :
    (∀ a, l.weightFiltration V a ≤ l'.weightFiltration V a) ↔
      ∀ n < 0, Comodule.coactComponent (M := V) (LaurentPolynomial.lcoeff R n ∘ₗ
        (genericPoint R l' * genericPoint R l.oppositeCocharacter).ofConv.toLinearMap) = 0 := by
  constructor
  · intro h n hn
    refine Submodule.hom_ext_of_iSup_eq_top (l.iSup_cocharacterWeightSpace_eq_top V)
      fun i v hv ↦ ?_
    rw [l.coactComponent_coeff_genericPoint_mul_oppositeCocharacter_of_mem_cocharacterWeightSpace
      l' hv, LinearMap.zero_apply]
    exact l'.mem_weightFiltration_iff.mp
      (h i (l.cocharacterWeightSpace_le_weightFiltration V le_rfl hv)) _ (by omega)
  · intro h a v hv
    refine l.weightFiltration_induction_on hv (fun i hi v hv ↦ ?_) fun _ _ ↦ Submodule.add_mem _
    refine l'.mem_weightFiltration_iff.mpr fun j hj ↦ ?_
    have hc :=
      l.coactComponent_coeff_genericPoint_mul_oppositeCocharacter_of_mem_cocharacterWeightSpace
        l' hv (j - i)
    rwa [h _ (by omega), LinearMap.zero_apply, add_sub_cancel, eq_comm] at hc

/-- If the filtrations of `l` on a representation lie in those of `l'`, then `l'(T) l(T⁻¹)` has no
negative coefficients on the matrix coefficients of that representation. -/
theorem coeff_genericPoint_mul_oppositeCocharacter_matrixCoefficient_eq_zero
    (l : H →ₐc[R] LaurentPolynomial R) {l' : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ a, l.weightFiltration V a ≤ l'.weightFiltration V a)
    (φ : Module.Dual R V) (v : V) {n : ℤ} (hn : n < 0) :
    ((genericPoint R l' * genericPoint R l.oppositeCocharacter).ofConv
      (Comodule.matrixCoefficient (C := H) φ v)).coeff n = 0 := by
  have hc := LinearMap.apply_matrixCoefficient (C := H) (LaurentPolynomial.lcoeff R n ∘ₗ
    (genericPoint R l' * genericPoint R l.oppositeCocharacter).ofConv.toLinearMap) φ v
  rw [(l.forall_weightFiltration_le_iff l' V).mp h n hn, LinearMap.zero_apply, map_zero] at hc
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LaurentPolynomial.lcoeff_apply] using hc

/-- If the weight filtration of `l` lies in that of `l'`, then `l'(T) l(T⁻¹)` takes polynomial
values on the algebra generated by the matrix coefficients. -/
theorem matrixCoefficientSubalgebra_le_polynomialSubalgebra_of_weightFiltration_le
    (l : H →ₐc[R] LaurentPolynomial R) {l' : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ a, l.weightFiltration V a ≤ l'.weightFiltration V a) :
    Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ≤
      (genericPoint R l' * genericPoint R l.oppositeCocharacter).ofConv.polynomialSubalgebra := by
  rw [Comodule.matrixCoefficientSubalgebra_le_iff]
  exact fun φ v ↦ AlgHom.mem_polynomialSubalgebra.mpr fun _ hn ↦
    l.coeff_genericPoint_mul_oppositeCocharacter_matrixCoefficient_eq_zero h φ v hn

/-- If the ratio `l'(T) l(T⁻¹)` extends over the origin, then on every representation each step of
the filtration of `l` lies in the corresponding step for `l'`. -/
theorem weightFiltration_le_of_ofPolyPoint_eq
    (l : H →ₐc[R] LaurentPolynomial R) {l' : H →ₐc[R] LaurentPolynomial R}
    {F : WithConv (H →ₐ[R] Polynomial R)}
    (hF : ofPolyPoint R F = genericPoint R l' * genericPoint R l.oppositeCocharacter)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V] (a : ℤ) :
    l.weightFiltration V a ≤ l'.weightFiltration V a := by
  refine (l.forall_weightFiltration_le_iff l' V).mpr (fun n hn ↦ ?_) a
  have hc : LaurentPolynomial.lcoeff R n ∘ₗ
      (genericPoint R l' * genericPoint R l.oppositeCocharacter).ofConv.toLinearMap = 0 := by
    ext x
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LaurentPolynomial.lcoeff_apply,
      LinearMap.zero_apply] using exists_ofPolyPoint_eq_iff.mp ⟨F, hF⟩ x n hn
  ext v
  simp only [hc, Comodule.coactComponent_apply, map_zero, LinearMap.zero_apply]

/-- If the ratio `l'(T) l(T⁻¹)` extends over the origin, its value there sends `a ⊗ v`, with `v` of
weight `i` for `l`, to `a ⊗ p(v)`, with `p` the projection onto the weight space of weight `i` for
`l'`. -/
theorem endOfPoint_evalZeroPoint_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) {l' : H →ₐc[R] LaurentPolynomial R}
    {A : Type*} [CommSemiring A] [Algebra R A] {F : WithConv (H →ₐ[R] Polynomial A)}
    (hF : ofPolyPoint A F = genericPoint A l' * genericPoint A l.oppositeCocharacter)
    (a : A) {i : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V i) :
    Comodule.endOfPoint V (evalZeroPoint A F).ofConv (a ⊗ₜ[R] v) =
      a ⊗ₜ[R] l'.cocharacterWeightProj V i v := by
  -- The value at the origin of the extension is the constant coefficient of the ratio.
  have hzero (t : V ⊗[R] H) : (LaurentPolynomial.lcoeff R 0).rTensor V
      ((LaurentPolynomial.C a : LaurentPolynomial A) • TensorProduct.comm R V (LaurentPolynomial A)
        ((ofPolyPoint A F).ofConv.toLinearMap.lTensor V t)) =
      a • TensorProduct.comm R V A ((evalZeroPoint A F).ofConv.toLinearMap.lTensor V t) := by
    induction t with
    | tmul w h => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  rw [Comodule.endOfPoint_tmul, ← hzero, ← Comodule.endOfPoint_tmul, hF,
    l.rTensor_coeff_endOfPoint_genericPoint_mul_oppositeCocharacter_tmul l' a hv, add_zero]

/-- **A vector spanning a line stable under a cocharacter is a weight vector**, over a domain and
for a vector on which some functional does not vanish. -/
theorem exists_mem_cocharacterWeightSpace_of_endOfPoint_genericPoint_eq [IsDomain R]
    (l : H →ₐc[R] LaurentPolynomial R) {v : V} {φ : Module.Dual R V} (hφ : φ v ≠ 0)
    {c : LaurentPolynomial R}
    (hc : Comodule.endOfPoint V (genericPoint R l).ofConv (1 ⊗ₜ v) = c ⊗ₜ v) :
    ∃ n, v ∈ l.cocharacterWeightSpace V n := by
  have hproj (n : ℤ) : l.cocharacterWeightProj V n v = c.coeff n • v := by
    have h := l.rTensor_coeff_endOfPoint_genericPoint_tmul (1 : R) 0 n v
    rw [map_one, LaurentPolynomial.T_zero, mul_one, hc] at h
    simpa using (congrArg (TensorProduct.lid R V) h).symm
  -- A nonzero component `cₙ v` is fixed by the projection, so `cₙ² = cₙ` and `cₙ = 1`.
  obtain ⟨n, hn, -⟩ := l.exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration
    (v := v) (by rintro rfl; simp at hφ)
  have hn0 : c.coeff n ≠ 0 := fun h ↦ hn (by rw [hproj, h, zero_smul])
  have h := congrArg φ (l.cocharacterWeightProj_cocharacterWeightProj_self n v)
  simp only [hproj, map_smul, smul_eq_mul] at h
  have h1 : c.coeff n = 1 :=
    mul_right_cancel₀ hφ ((mul_left_cancel₀ hn0 h).trans (one_mul _).symm)
  exact ⟨n, by simpa [hproj, h1] using l.cocharacterWeightProj_mem n v⟩

end GenericPoint

section Conjugate

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The inverse generic point `l(T)⁻¹` multiplies a vector of weight `n` by `T⁻ⁿ`. -/
theorem endOfPoint_genericPoint_inv_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (a : LaurentPolynomial A) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (genericPoint A l)⁻¹.ofConv (a ⊗ₜ[R] v) =
      (a * LaurentPolynomial.T (-n)) ⊗ₜ[R] v := by
  rw [← genericPoint_oppositeCocharacter,
    l.endOfPoint_genericPoint_oppositeCocharacter_tmul_of_mem_cocharacterWeightSpace a hv]

/-- **The conjugate of a point by the generic point, on a weight vector.** On a vector `v` of
weight `n`, the point `l(T) g l(T)⁻¹` acts as `l(T) g` on `T⁻ⁿ v`. -/
theorem endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (conjugate A l g).ofConv (1 ⊗ₜ[R] v) =
      Comodule.endOfPoint V (genericPoint A l).ofConv
        (Comodule.endOfPoint V (constPoint A g).ofConv (LaurentPolynomial.T (-n) ⊗ₜ[R] v)) := by
  simp only [conjugate_apply, Comodule.endOfPoint_convMul, LinearMap.comp_apply,
    l.endOfPoint_genericPoint_inv_tmul_of_mem_cocharacterWeightSpace _ hv, one_mul]

/-- If the ratio `l'(T) l(T)⁻¹` extends over the origin, its value there sends a vector of weight
`i` for `l` to its component of weight `i` for `l'`. -/
theorem basePointsRepresentation_evalZeroPoint_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) {l' : H →ₐc[R] LaurentPolynomial R}
    {F : WithConv (H →ₐ[R] Polynomial R)}
    (hF : ofPolyPoint R F = genericPoint R l' * (genericPoint R l)⁻¹)
    {i : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V i) :
    Comodule.basePointsRepresentation V (evalZeroPoint R F) v =
      l'.cocharacterWeightProj V i v := by
  rw [← genericPoint_oppositeCocharacter] at hF
  rw [Comodule.basePointsRepresentation_apply,
    l.endOfPoint_evalZeroPoint_tmul_of_mem_cocharacterWeightSpace hF 1 hv, TensorProduct.lid_tmul,
    one_smul]

end Conjugate

section BasePoints

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- A point `l(s)` of a cocharacter `l : H →ₐc[R] R[T;T⁻¹]` acts on the `m`-weight space of
`l` by multiplication by `s ^ m`. -/
theorem basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) (s : Rˣ) {m : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V m) :
    Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom R l s) v =
      ((s ^ m : Rˣ) : R) • v := by
  rw [Comodule.basePointsRepresentation_apply,
    l.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace s 1 hv, one_mul,
    TensorProduct.lid_tmul]

/-- Let `s` be a unit of infinite order in a domain `R`. On a torsion-free representation, the
`m`-weight space of a cocharacter `l` is the eigenspace of the point `l(s)` for the eigenvalue
`s ^ m`. -/
theorem cocharacterWeightSpace_eq_eigenspace_pointsHom {R H : Type*} [CommRing R] [IsDomain R]
    [Semiring H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommGroup V]
    [Module R V] [Module.IsTorsionFree R V] [Comodule R H V] {s : Rˣ} (hs : ¬IsOfFinOrder s)
    (m : ℤ) : l.cocharacterWeightSpace V m =
      (Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom R l s)).eigenspace
        ((s ^ m : Rˣ) : R) := by
  set f := Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom R l s)
  have hle : l.cocharacterWeightSpace V ≤ fun n : ℤ ↦ f.eigenspace ((s ^ n : Rˣ) : R) :=
    fun n v hv ↦ Module.End.mem_eigenspace_iff.mpr
      (l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s hv)
  have hind : iSupIndep fun n : ℤ ↦ f.eigenspace ((s ^ n : Rˣ) : R) :=
    f.eigenspaces_iSupIndep.comp
      (Units.val_injective.comp (injective_zpow_iff_not_isOfFinOrder.mpr hs))
  exact congrFun ((hind.le_iff_eq_of_iSup_eq_top (l.iSup_cocharacterWeightSpace_eq_top V)).mp hle) m

/-- On a vector of weight `m` for `l`, the product `g l(s)` acts as `s ^ m` times `g`. -/
theorem basePointsRepresentation_mul_pointsHom_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R)) (s : Rˣ) {m : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V m) :
    Comodule.basePointsRepresentation V (g * Cocharacter.pointsHom R l s) v =
      ((s ^ m : Rˣ) : R) • Comodule.basePointsRepresentation V g v := by
  rw [map_mul, mul_apply_eq_comp,
    l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s hv, _root_.map_smul]

end BasePoints

section CoeffConjugate

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **The coefficients of the action of a conjugate.** For a vector `v` of weight `n`, the
coefficient of `Tʲ` in `l(T) g l(T)⁻¹ · v` is the component of `g · v` of weight `n + j`. -/
theorem rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) (j : ℤ) :
    (LaurentPolynomial.lcoeff R j).rTensor V
        (Comodule.endOfPoint V (conjugate A l g).ofConv (1 ⊗ₜ[R] v)) =
      (l.cocharacterWeightProj V (n + j)).baseChange A
        (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v)) := by
  rw [l.endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace g hv,
    Comodule.endOfPoint_tmul, Comodule.endOfPoint_tmul, one_smul]
  induction Comodule.coact (R := R) (C := H) v using TensorProduct.inductionOn with
  | tmul w h =>
    have hT : (LaurentPolynomial.T (-n) : LaurentPolynomial A) •
        (LaurentPolynomial.C (g.ofConv h) ⊗ₜ[R] w) =
          (LaurentPolynomial.C (g.ofConv h) * LaurentPolynomial.T (-n)) ⊗ₜ[R] w := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
    simp [hT, rTensor_coeff_endOfPoint_genericPoint_tmul, add_comm, -Comodule.endOfPoint_tmul]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- Suppose that the coefficients of `Tʲ` in the conjugate `l(T) g l(T)⁻¹` are given by a linear
map `f`. Then on a vector `v` of weight `n`, with coaction `∑ v₀ ⊗ v₁`, the component of `g · v` of
weight `n + j` is `∑ f(v₁) ⊗ v₀`. -/
theorem baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] {g : WithConv (H →ₐ[R] A)} {j : ℤ} {f : H →ₗ[R] A}
    (hf : ∀ h, ((conjugate A l g).ofConv h).coeff j = f h) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    (l.cocharacterWeightProj V (n + j)).baseChange A (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v)) =
      TensorProduct.comm R V A (f.lTensor V (Comodule.coact v)) := by
  have h : LaurentPolynomial.lcoeff R j ∘ₗ
        (conjugate A l g).ofConv.toLinearMap = f := by
    ext h
    simpa using hf h
  rw [← l.rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace g hv,
    Comodule.endOfPoint_tmul, one_smul, LinearMap.rTensor_comm, ← LinearMap.lTensor_comp_apply, h]

/-- On the matrix coefficient of a vector `v` of weight `n` against a functional `φ`, the
coefficient of `Tʲ` in the conjugate `l(T) g l(T)⁻¹` is the value of `φ` on the component of
`g · v` of weight `n + j`. -/
theorem coeff_conjugate_matrixCoefficient_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
    (φ : Module.Dual R V) {n : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V n) (j : ℤ) :
    ((conjugate A l g).ofConv (Comodule.matrixCoefficient φ v)).coeff j =
      Module.Dual.baseChange A φ ((l.cocharacterWeightProj V (n + j)).baseChange A
        (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v))) := by
  rw [← l.rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace g hv,
    ← Comodule.baseChange_endOfPoint_one_tmul]
  -- Taking a Laurent coefficient commutes with the scalar extension of `φ`.
  induction Comodule.endOfPoint V (conjugate A l g).ofConv (1 ⊗ₜ[R] v)
    using TensorProduct.inductionOn with
  | tmul p w => simp
  | add x y hx hy => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hx, hy]

end CoeffConjugate

section RightTranslate

variable {R H A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **Right translation by the generic point on weight vectors of the coordinate ring.** A function
`h` of weight `n` for right translation satisfies `h(g l(T)) = h(g) Tⁿ`. -/
theorem mul_genericPoint_ofConv_of_mem_cocharacterWeightSpace [Semiring H] [Bialgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] LaurentPolynomial A)) {n : ℤ} {h : H}
    (hh : h ∈ l.cocharacterWeightSpace H n) :
    (g * genericPoint A l).ofConv h = g.ofConv h * LaurentPolynomial.T n := by
  have hc := l.mem_cocharacterWeightSpace.mp hh
  rw [Comodule.instSelf_coact, l.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap,
    ← LinearMap.lTensor_def] at hc
  rw [← toConv_ofConv g, ← toConv_ofConv (genericPoint A l), genericPoint_ofConv,
    AlgHom.convMul_toConv_comp_apply, hc]
  simp

/-- **Dominance can be checked at the limit.** Let `F` be a polynomial family of points of `G`. If a
function on `G` is determined by its value at `F(0)`, then it is determined by its value at
`F(T) l(T)`. -/
theorem ofPolyPoint_mul_genericPoint_ofConv_injective [Ring H] [Bialgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) {F : WithConv (H →ₐ[R] Polynomial A)}
    (hF : Function.Injective (evalZeroPoint A F).ofConv) :
    Function.Injective (ofPolyPoint A F * genericPoint A l).ofConv := by
  refine (injective_iff_map_eq_zero _).mpr fun h h0 ↦ by_contra fun hh ↦ ?_
  -- For the lowest weight `n` of `h`, the coefficient of `Tⁿ` is the value at `F(0)` of the
  -- component of weight `n`.
  obtain ⟨n, hne, hfil⟩ := l.exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration hh
  obtain ⟨s, hs, hn⟩ := ((l.eventually_sum_cocharacterWeightProj h).and
    (Filter.eventually_finset_mem_atTop n)).exists
  refine hne ((injective_iff_map_eq_zero _).mp hF _ ?_)
  have hc := congrArg (·.coeff n) h0
  rw [← hs, map_sum] at hc
  simp only [l.mul_genericPoint_ofConv_of_mem_cocharacterWeightSpace _
    (l.cocharacterWeightProj_mem _ h)] at hc
  rw [AddMonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single_of_mem n hn] at hc
  · rw [← coeff_zero_ofPolyPoint_ofConv_apply]
    simpa using hc
  · intro m _ hmn
    rcases hmn.lt_or_gt with hlt | hgt
    · simp [l.mem_weightFiltration_iff.mp hfil m hlt]
    · rw [LaurentPolynomial.coeff_mul_T]
      exact exists_ofPolyPoint_eq_iff.mp ⟨F, rfl⟩ _ _ (by omega)

end RightTranslate

end BialgHom

namespace TauCeti

/-- **A point that is the value of a cocharacter acts on weight vectors by powers.** If the point
`p ∈ G(L)` is `l(u)`, for a cocharacter `l` over `L` and a unit `u` of `L`, then it multiplies a
vector of weight `n` for `l` in `L ⊗ V` by `u ^ n`. -/
theorem Comodule.endOfPoint_eq_zpow_smul_of_mem_cocharacterWeightSpace {E L H V : Type*}
    [CommSemiring E] [CommSemiring L] [Algebra E L] [Semiring H] [Bialgebra E H]
    [AddCommMonoid V] [Module E V] [Comodule E H V] {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
    {u : Lˣ} {p : WithConv (H →ₐ[E] L)}
    (hp : AlgHom.baseChangePointsMulEquiv p = pointsHom L l u) {n : ℤ}
    {x : L ⊗[E] V} (hx : letI := Comodule.baseChange (R := E) (H := H) (M := V) L
      x ∈ l.cocharacterWeightSpace (L ⊗[E] V) n) :
    Comodule.endOfPoint V p.ofConv x = ((u ^ n : Lˣ) : L) • x := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := V) L
  have hl := Comodule.cancelBaseChange_endOfPoint_liftEquiv (K := L) p.ofConv ((1 : L) ⊗ₜ[L] x)
  rw [← AlgHom.baseChangePointsMulEquiv_apply_ofConv, hp,
    l.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace u 1 hx, one_mul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid, TensorProduct.lid_tmul,
    TensorProduct.lid_tmul, one_smul] at hl
  exact hl.symm

end TauCeti
