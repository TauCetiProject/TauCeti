/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.FieldTheory.IsCi.RationalFunctions
public import TauCeti.RingTheory.IsTensorProduct.Pushout
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Integral
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.MvPolynomial.BasisCoordinates
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Systems of equations over fields of bounded transcendence degree

Let `B` be a commutative `A`-algebra with a finite basis of `m` elements. A system of polynomial
equations over `B` in `N` variables is a system over `A` of `m` times as many equations in `m N`
variables, of at most the same degrees. So if every system over `A` without constant terms, in more
than `∑ (deg p_j) ^ n` variables, has a nonzero solution, then the same holds over `B`.

Let `R` be a real closed field and `F` an extension field of transcendence degree at most `n`. The
coefficients of a system over `F ⊕ iF`, where `i ^ 2 = -1`, lie in `E ⊕ iE` for a finite extension
`E` of a field `K` of rational functions over `R` in at most `n` variables. So the statement on
systems passes from `K ⊕ iK`, where it is the Tsen–Lang theorem for rational function fields, to
`F ⊕ iF`. The algebra `F ⊕ iF` is a field only if `-1` is not a square in `F`; the results hold in
both cases.

## Main results

* `TauCeti.exists_ne_zero_forall_eval_eq_zero_of_basis`: the passage of the statement on systems
  from `A` to an `A`-algebra with a finite basis.
* `TauCeti.exists_ne_zero_forall_eval_eq_zero_of_isAlgebraic`: the same passage under base change
  along an algebraic field extension.
* `TauCeti.exists_ne_zero_forall_eval_eq_zero_of_trdeg_le` and `TauCeti.isCi_of_trdeg_le`: the
  system theorem and the `C_n` property for extensions of transcendence degree at most `n` over
  an algebraically closed field.
* `TauCeti.exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_trdeg_le`: finitely many
  polynomials `p_j` over `F ⊕ iF` without constant term, in more than `∑ (deg p_j) ^ n` variables,
  have a nonzero common zero.
* `TauCeti.exists_ne_zero_sum_re_eq_zero_and_sum_im_eq_zero_of_trdeg_le`: a diagonal quadratic form
  over `F ⊕ iF` in more than `2 ^ n` variables has a nonzero zero, written out in real and imaginary
  parts.

## References

* S. Lang, *On quasi algebraic closure*, Ann. of Math. (2) **55** (1952), 373–390.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56, 2008, Theorem 97.7 (p. 386), for
  extensions of any transcendence degree over a `C_i` field.
-/

public section

open MvPolynomial

namespace TauCeti

section Basis

variable {ι κ μ A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Fintype μ] [Nonempty μ]

/-- Let `e` be a finite nonempty basis of the commutative `A`-algebra `B`. Suppose that finitely
many polynomials `q_j` over `A` without constant term, in more than `∑ (deg q_j) ^ n` variables,
always have a common zero over `A` other than the origin. Then the same holds over `B`. For a system
over `B` with equations `S` and variables `ι`, the hypothesis is needed only for the systems over
`A` with one equation for each member of `S × μ` and with the variables `ι × μ`, where `μ` is the
index type of the basis. -/
theorem exists_ne_zero_forall_eval_eq_zero_of_basis (e : Module.Basis μ A B) {n : ℕ} {S : Finset κ}
    (hA : ∀ q : κ × μ → MvPolynomial (ι × μ) A,
      (∀ j ∈ S ×ˢ Finset.univ, constantCoeff (q j) = 0) →
      ∑ j ∈ S ×ˢ Finset.univ, (q j).totalDegree ^ n < Nat.card (ι × μ) →
      ∃ z : ι × μ → A, z ≠ 0 ∧ ∀ j ∈ S ×ˢ Finset.univ, eval z (q j) = 0)
    {p : κ → MvPolynomial ι B} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ n < Nat.card ι) :
    ∃ x : ι → B, x ≠ 0 ∧ ∀ j ∈ S, eval x (p j) = 0 := by
  choose q hdeg hq0 hq using fun j ↦ (p j).exists_eval_sum_smul_basis_eq e
  obtain ⟨z, hz, hz0⟩ := hA (fun j ↦ q j.1 j.2)
    (fun j hj ↦ hq0 _ (h0 _ (Finset.mem_product.mp hj).1) _) <| by
      rw [Finset.sum_product, Nat.card_prod, Nat.card_eq_fintype_card (α := μ)]
      calc ∑ j ∈ S, ∑ k, (q j k).totalDegree ^ n
          ≤ ∑ j ∈ S, ∑ _k : μ, (p j).totalDegree ^ n := by gcongr; exact hdeg _ _
        _ = (∑ j ∈ S, (p j).totalDegree ^ n) * Fintype.card μ := by
          simp [Finset.mul_sum, mul_comm]
        _ < _ := Nat.mul_lt_mul_of_pos_right h Fintype.card_pos
  refine ⟨fun i ↦ ∑ k, z (i, k) • e k, fun hx ↦ hz (funext fun i ↦ ?_), fun j hj ↦ ?_⟩
  · exact Fintype.linearIndependent_iff.mp e.linearIndependent _ (congrFun hx i.1) i.2
  · rw [hq]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [hz0 (j, k) (Finset.mem_product.mpr ⟨hj, Finset.mem_univ k⟩), zero_smul]

end Basis

open Algebra.IsPushout

variable {ι κ : Type*}

/-- Solvability of systems without constant terms passes from a `K`-algebra `A` to its base
change `B` along an algebraic field extension `F/K`. Only systems indexed by the original equations
and variables paired with a finite basis index are needed over `A`. -/
theorem exists_ne_zero_forall_eval_eq_zero_of_isAlgebraic (K F A : Type*) {B : Type*}
    [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra F B] [Algebra A B] [IsScalarTower K A B]
    [IsScalarTower K F B] [Algebra.IsPushout K F A B] {n : ℕ} {S : Finset κ}
    (hA : ∀ (m : ℕ) [NeZero m] (q : κ × Fin m → MvPolynomial (ι × Fin m) A),
      (∀ j ∈ S ×ˢ Finset.univ, constantCoeff (q j) = 0) →
      ∑ j ∈ S ×ˢ Finset.univ, (q j).totalDegree ^ n < Nat.card (ι × Fin m) →
      ∃ z : ι × Fin m → A, z ≠ 0 ∧ ∀ j ∈ S ×ˢ Finset.univ, eval z (q j) = 0)
    {p : κ → MvPolynomial ι B} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ n < Nat.card ι) :
    ∃ z : ι → B, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
  classical
  have := Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout K F A B)
  obtain ⟨E, hE, hT⟩ := exists_fg_subset_range_tensorSubalgebraHom K A F
    (S.biUnion fun j ↦ (p j).coeffs)
  have : Module.Finite K E := by
    obtain ⟨t, ht⟩ := hE
    rw [← ht]
    exact Algebra.finite_adjoin_of_finite_of_isIntegral t.finite_toSet
      fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let φ := (tensorSubalgebraHom A B E).toRingHom
  have hφ : Function.Injective φ := tensorSubalgebraHom_injective E
  have hp : ∀ j ∈ S, ∃ q, map (σ := ι) φ q = p j := fun j hj ↦
    mem_range_map_iff_coeffs_subset.mpr fun _ hc ↦ hT (Finset.mem_biUnion.mpr ⟨j, hj, hc⟩)
  have : NeZero (Module.finrank K E) := ⟨Module.finrank_pos.ne'⟩
  choose! q hq using hp
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_forall_eval_eq_zero_of_basis
    ((Module.finBasis K E).baseChange A) (S := S) (p := q) (hA _)
    (fun j hj ↦ hφ <| by rw [← constantCoeff_map, hq j hj, h0 j hj, map_zero])
    ((Finset.sum_congr rfl fun j hj ↦ by
      rw [← totalDegree_map_of_injective _ hφ, hq j hj]).trans_lt h)
  refine ⟨φ ∘ z, (Function.comp_ne_zero_iff z hφ (map_zero φ)).mpr hz, fun j hj ↦ ?_⟩
  rw [← hq j hj, ← map_eval, hz0 j hj, map_zero]

/-- Reduce the degree bound to the size of a transcendence basis, discarding zero equations. -/
private theorem exists_ne_zero_forall_eval_eq_zero_of_transcendenceBasis
    (R : Type*) {F B : Type*} [Field R] [Field F] [Algebra R F] [CommRing B] {n : ℕ}
    (hF : Algebra.trdeg R F ≤ n) {S : Finset κ} {p : κ → MvPolynomial ι B}
    (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ n < Nat.card ι)
    (hK : ∀ (s : Set F) [Finite s] [Algebra (FractionRing (MvPolynomial s R)) F]
      [Algebra.IsAlgebraic (FractionRing (MvPolynomial s R)) F] (T : Finset κ),
      (∀ j ∈ T, constantCoeff (p j) = 0) →
      ∑ j ∈ T, (p j).totalDegree ^ Nat.card s < Nat.card ι →
      ∃ z : ι → B, z ≠ 0 ∧ ∀ j ∈ T, eval z (p j) = 0) :
    ∃ z : ι → B, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R F
  have hsn : Cardinal.mk s ≤ n := hs.cardinalMk_eq_trdeg.trans_le hF
  have : Finite s := Cardinal.mk_lt_aleph0_iff.mp (hsn.trans_lt Cardinal.natCast_lt_aleph0)
  have hcard : Nat.card s ≤ n := by exact_mod_cast (Nat.cast_card (α := s)).trans_le hsn
  -- `F` is algebraic over the field `K` of rational functions in the elements of `s`.
  let := (aeval ((↑) : s → F) : MvPolynomial s R →ₐ[R] F).toAlgebra
  have : FaithfulSMul (MvPolynomial s R) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hs.1
  let K := FractionRing (MvPolynomial s R)
  let : Algebra K F := FractionRing.liftAlgebra _ _
  have : Algebra.IsAlgebraic K F := IsFractionRing.comap_isAlgebraic_iff.mp <|
    hs.isAlgebraic_mvPolynomial fun P ↦ by rw [AlgHom.algebraMap_toAlgebra_apply]
  -- The equations of degree zero are trivial. Leave them out, since `0 ^ 0 = 1`.
  obtain ⟨z, hz, hz0⟩ := hK s (S.filter fun j ↦ (p j).totalDegree ≠ 0)
    (fun j hj ↦ h0 j (Finset.mem_filter.mp hj).1)
    (((Finset.sum_le_sum fun j hj ↦ Nat.pow_le_pow_right
      (Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2) hcard).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S))).trans_lt h)
  refine ⟨z, hz, fun j hj ↦ ?_⟩
  by_cases hj' : (p j).totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hj', eval_C, ← constantCoeff_eq, h0 j hj]
  · exact hz0 j (Finset.mem_filter.mpr ⟨hj, hj'⟩)

section AlgebraicallyClosed

variable (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F] {n : ℕ}

/-- Over an extension of transcendence degree at most `n` of an algebraically closed field,
systems without constant terms in more than `∑ (deg p_j) ^ n` variables have a nonzero zero. -/
theorem exists_ne_zero_forall_eval_eq_zero_of_trdeg_le (hF : Algebra.trdeg k F ≤ n)
    {S : Finset κ} {p : κ → MvPolynomial ι F} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ n < Nat.card ι) :
    ∃ z : ι → F, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
  refine exists_ne_zero_forall_eval_eq_zero_of_transcendenceBasis k hF h0 h ?_
  intro s _ _ _ T hT hdeg
  let K := FractionRing (MvPolynomial s k)
  exact exists_ne_zero_forall_eval_eq_zero_of_isAlgebraic K F K
    (fun _ _ _ ↦ exists_ne_zero_forall_eval_eq_zero_of_isLocalization k
      (le_refl (nonZeroDivisors (MvPolynomial s k)))) hT hdeg

/-- **Tsen–Lang**: an extension of transcendence degree at most `n` over an algebraically
closed field is `C_n`. -/
theorem isCi_of_trdeg_le (hF : Algebra.trdeg k F ≤ n) : IsCi n F := by
  refine isCi_iff.mpr fun N d f hd hf hN ↦ ?_
  obtain ⟨x, hx, h⟩ := exists_ne_zero_forall_eval_eq_zero_of_trdeg_le k hF
    (S := {()}) (p := fun _ ↦ f) (fun _ _ ↦ hf.constantCoeff_eq_zero hd.ne') (by
      rw [Finset.sum_singleton, Nat.card_fin]
      exact (Nat.pow_le_pow_left hf.totalDegree_le _).trans_lt hN)
  exact ⟨x, hx, h () (Finset.mem_singleton_self _)⟩

end AlgebraicallyClosed

section RealClosed

variable (R : Type*) [Field R] [IsRealClosed R]

attribute [local instance] QuadraticAlgebra.algebra in
/-- Let `R` be a real closed field and `F` an extension field of transcendence degree at most `n`.
Let `F ⊕ iF`, where `i ^ 2 = -1`, be the algebra `QuadraticAlgebra F (-1) 0`. Finitely many
polynomials `p_j` over `F ⊕ iF` with constant coefficient zero, in more than `∑ (deg p_j) ^ n`
variables, have a common zero over `F ⊕ iF` other than the origin. -/
theorem exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_trdeg_le {F : Type*} [Field F]
    [Algebra R F] {n : ℕ} (hF : Algebra.trdeg R F ≤ n) {S : Finset κ}
    {p : κ → MvPolynomial ι (QuadraticAlgebra F (-1) 0)} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ n < Nat.card ι) :
    ∃ z : ι → QuadraticAlgebra F (-1) 0, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
  refine exists_ne_zero_forall_eval_eq_zero_of_transcendenceBasis R hF h0 h ?_
  intro s _ _ _ T
  let K := FractionRing (MvPolynomial s R)
  clear h0 h
  revert p
  rw [show (-1 : F) = algebraMap K F (-1) by simp, show (0 : F) = algebraMap K F 0 by simp]
  intro p hT hdeg
  exact exists_ne_zero_forall_eval_eq_zero_of_isAlgebraic K F (QuadraticAlgebra K (-1) 0)
    (fun _ _ _ ↦ exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra R
      (le_refl (nonZeroDivisors (MvPolynomial s R)))) hT hdeg

/-- Let `R` be a real closed field and `F` an extension field of transcendence degree at most `n`. A
diagonal quadratic form `∑ j, (a j + i b j) z j ^ 2` with coefficients in `F ⊕ iF`, where
`i ^ 2 = -1`, in more than `2 ^ n` variables has a zero `z = u + i v` over `F ⊕ iF` other than the
origin. The two equations say that the real and the imaginary part of the value of the form at
`u + i v` vanish. -/
theorem exists_ne_zero_sum_re_eq_zero_and_sum_im_eq_zero_of_trdeg_le [Fintype ι] {F : Type*}
    [Field F] [Algebra R F] {n : ℕ} (hF : Algebra.trdeg R F ≤ n) (h : 2 ^ n < Fintype.card ι)
    (a b : ι → F) :
    ∃ u v : ι → F, (u ≠ 0 ∨ v ≠ 0) ∧
      ∑ j, (a j * (u j ^ 2 - v j ^ 2) - 2 * b j * u j * v j) = 0 ∧
      ∑ j, (b j * (u j ^ 2 - v j ^ 2) + 2 * a j * u j * v j) = 0 := by
  have hp := isHomogeneous_diagonalForm 2 fun j ↦ (⟨a j, b j⟩ : QuadraticAlgebra F (-1) 0)
  obtain ⟨z, hz, h0⟩ := exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_trdeg_le R hF
    (S := {()}) (p := fun _ ↦ diagonalForm 2 _)
    (fun _ _ ↦ hp.constantCoeff_eq_zero two_ne_zero) (by
      rw [Finset.sum_singleton, Nat.card_eq_fintype_card (α := ι)]
      exact (Nat.pow_le_pow_left hp.totalDegree_le _).trans_lt h)
  exact ⟨fun j ↦ (z j).re, fun j ↦ (z j).im,
    ne_zero_and_sum_re_eq_zero_and_sum_im_eq_zero_of_eval_diagonalForm_eq_zero hz
      (h0 () (Finset.mem_singleton_self _))⟩

end RealClosed

end TauCeti
