/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.FieldTheory.IsCi.RationalFunctions
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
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

section RealClosed

variable {ι κ : Type*} (R : Type*) [Field R] [IsRealClosed R]

attribute [local instance] QuadraticAlgebra.algebra in
/-- The statement on systems over `E ⊕ iE`, for a finite extension `E` of the field `K` of
rational functions over a real closed field `R` in finitely many variables. -/
private theorem exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_finite {σ K E : Type*}
    [Finite σ] [Field K] [Algebra (MvPolynomial σ R) K] [IsFractionRing (MvPolynomial σ R) K]
    [Field E] [Algebra K E] [Module.Finite K E] {S : Finset κ}
    {p : κ → MvPolynomial ι (QuadraticAlgebra E (-1) 0)} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ Nat.card σ < Nat.card ι) :
    ∃ z : ι → QuadraticAlgebra E (-1) 0, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
  revert p
  rw [show (-1 : E) = algebraMap K E (-1) by simp, show (0 : E) = algebraMap K E 0 by simp]
  intro p h0 h
  have hb := (Algebra.IsPushout.symm (QuadraticAlgebra.isPushout E (-1 : K) 0)).out
  have : Nonempty (Fin (Module.finrank K E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  exact exists_ne_zero_forall_eval_eq_zero_of_basis (hb.basis (Module.finBasis K E))
    (fun _ ↦ exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra R
      (le_refl (nonZeroDivisors (MvPolynomial σ R)))) h0 h

/-- The statement on systems over `F ⊕ iF`, for an algebraic extension `F` of the field `K` of
rational functions over a real closed field `R` in finitely many variables. -/
private theorem exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_isAlgebraic {σ K F : Type*}
    [Finite σ] [Field K] [Algebra (MvPolynomial σ R) K] [IsFractionRing (MvPolynomial σ R) K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] {S : Finset κ}
    {p : κ → MvPolynomial ι (QuadraticAlgebra F (-1) 0)} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ Nat.card σ < Nat.card ι) :
    ∃ z : ι → QuadraticAlgebra F (-1) 0, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
  classical
  -- The coefficients lie in a finite extension `E` of `K`.
  let T : Set (QuadraticAlgebra F (-1) 0) := (S.biUnion fun j ↦ (p j).coeffs : Finset _)
  have hT : T.Finite := Finset.finite_toSet _
  let E := IntermediateField.adjoin K ((fun c ↦ c.re) '' T ∪ (fun c ↦ c.im) '' T)
  have : FiniteDimensional K E := by
    have := ((hT.image fun c ↦ c.re).union (hT.image fun c ↦ c.im)).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let φ : QuadraticAlgebra E (-1) 0 →+* QuadraticAlgebra F (-1) 0 :=
    { toFun z := ⟨z.re, z.im⟩
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' _ _ := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' _ _ := by ext <;> simp }
  have hφ : Function.Injective φ := fun x y hxy ↦ QuadraticAlgebra.ext
    (Subtype.ext (congrArg QuadraticAlgebra.re hxy))
    (Subtype.ext (congrArg QuadraticAlgebra.im hxy))
  have hp : ∀ j ∈ S, ∃ q, map (σ := ι) φ q = p j := fun j hj ↦ by
    refine mem_range_map_iff_coeffs_subset.mpr fun c hc ↦ ?_
    have hcT : c ∈ T := Finset.mem_biUnion.mpr ⟨j, hj, hc⟩
    exact ⟨⟨⟨c.re, IntermediateField.subset_adjoin _ _ (.inl (Set.mem_image_of_mem _ hcT))⟩,
      ⟨c.im, IntermediateField.subset_adjoin _ _ (.inr (Set.mem_image_of_mem _ hcT))⟩⟩, rfl⟩
  choose! q hq using hp
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_finite R
    (σ := σ) (K := K) (S := S) (p := q)
    (fun j hj ↦ hφ <| by rw [← constantCoeff_map, hq j hj, h0 j hj, map_zero])
    ((Finset.sum_congr rfl fun j hj ↦ by
      rw [← totalDegree_map_of_injective _ hφ, hq j hj]).trans_lt h)
  refine ⟨φ ∘ z, (Function.comp_ne_zero_iff z hφ (map_zero φ)).mpr hz, fun j hj ↦ ?_⟩
  rw [← hq j hj, ← map_eval, hz0 j hj, map_zero]

/-- Let `R` be a real closed field and `F` an extension field of transcendence degree at most `n`.
Let `F ⊕ iF`, where `i ^ 2 = -1`, be the algebra `QuadraticAlgebra F (-1) 0`. Finitely many
polynomials `p_j` over `F ⊕ iF` with constant coefficient zero, in more than `∑ (deg p_j) ^ n`
variables, have a common zero over `F ⊕ iF` other than the origin. -/
theorem exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_trdeg_le {F : Type*} [Field F]
    [Algebra R F] {n : ℕ} (hF : Algebra.trdeg R F ≤ n) {S : Finset κ}
    {p : κ → MvPolynomial ι (QuadraticAlgebra F (-1) 0)} (h0 : ∀ j ∈ S, constantCoeff (p j) = 0)
    (h : ∑ j ∈ S, (p j).totalDegree ^ n < Nat.card ι) :
    ∃ z : ι → QuadraticAlgebra F (-1) 0, z ≠ 0 ∧ ∀ j ∈ S, eval z (p j) = 0 := by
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
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_forall_eval_eq_zero_quadraticAlgebra_of_isAlgebraic R
    (σ := s) (K := K) (S := S.filter fun j ↦ (p j).totalDegree ≠ 0) (p := p)
    (fun j hj ↦ h0 j (Finset.mem_filter.mp hj).1)
    (((Finset.sum_le_sum fun j hj ↦ Nat.pow_le_pow_right
      (Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2) hcard).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S))).trans_lt h)
  refine ⟨z, hz, fun j hj ↦ ?_⟩
  by_cases hj' : (p j).totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hj', eval_C, ← constantCoeff_eq, h0 j hj]
  · exact hz0 j (Finset.mem_filter.mpr ⟨hj, hj'⟩)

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
  exact exists_sum_re_eq_zero_and_sum_im_eq_zero_of_eval_diagonalForm hz
    (h0 () (Finset.mem_singleton_self _))

end RealClosed

end TauCeti
