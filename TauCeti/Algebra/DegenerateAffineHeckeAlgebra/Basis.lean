/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DegenerateAffineHeckeAlgebra.Polynomial
public import Mathlib.RingTheory.AlgebraTower

import TauCeti.RingTheory.MvPolynomial.Demazure.Swap

/-!
# The PBW basis of the degenerate affine Hecke algebra

Over every commutative ring `k`, the products `x^a * w` of a monomial in the generators `x r` and a
permutation `w` form a `k`-basis of the degenerate affine Hecke algebra `H_n`. Equivalently, `H_n`
is free as a left module over the polynomial ring `k[x₀, …, x_(n-1)]`, with basis the
permutations.

The proof lets `H_n` act on the free polynomial module with basis the symmetric group: `x r`
multiplies the coefficients by `X r`, and `s i` acts by
`s i (g ⊗ w) = (s i • g) ⊗ s i w + ∂ g ⊗ w`, with `∂` the divided difference
`(g - s i • g) / (X (i + 1) - X i)`. The product `f * w` sends `1 ⊗ 1` to `f ⊗ w`, so the action on
`1 ⊗ 1` is inverse to the map `f ⊗ w ↦ f * w`.

## Main definitions

* `TauCeti.DegenerateAffineHeckeAlgebra.polynomialPermRepresentation`: the action on the free
  polynomial module with basis the symmetric group.
* `TauCeti.DegenerateAffineHeckeAlgebra.polynomialBasis`: the basis of permutations over the
  polynomial ring.
* `TauCeti.DegenerateAffineHeckeAlgebra.basis`: the PBW basis over the coefficient ring.

## Main results

* `TauCeti.DegenerateAffineHeckeAlgebra.basis_apply_wordProd`: the PBW basis vectors in terms of
  the generators, for any choice of words for the permutations.
* `TauCeti.DegenerateAffineHeckeAlgebra.polynomialMap_injective` and
  `TauCeti.DegenerateAffineHeckeAlgebra.groupAlgebraMap_injective`: the polynomial ring and the
  group algebra of the symmetric group are subalgebras.
* `TauCeti.DegenerateAffineHeckeAlgebra.polynomialPermRepresentation_injective`: the action is
  faithful.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov-Lauda algebras*,
  Section 3.1, for the basis theorem.
* R. Rouquier, *2-Kac-Moody algebras*, arXiv:0812.5023, Section 3.1.2.
* The organization of `polynomialBasis`, `basis` and the freeness and finiteness instances follows
  `TauCeti.Algebra.NilHecke.Basis`.
-/

public section

noncomputable section

namespace TauCeti.DegenerateAffineHeckeAlgebra

open BraidGroup MvPolynomial

section SwapDemazure

/-! ### Transpositions twisted by divided differences

For a group `G`, an element `a : G` and an ordered pair `i ≠ j` of variables, the operator
`g ⊗ w ↦ (swap i j • g) ⊗ a w + ∂ g ⊗ w` on the free polynomial module with basis `G`. -/

variable {R σ G : Type*} [CommRing R] [DecidableEq σ] [Group G] {i j l m : σ}

/-- The operator `g ⊗ w ↦ (swap i j • g) ⊗ a w + ∂ g ⊗ w`. -/
private def swapDemazure (h : i ≠ j) (a : G) : Module.End R (G →₀ MvPolynomial σ R) :=
  Finsupp.lsum R fun w ↦
    Finsupp.lsingle (a * w) ∘ₗ (rename (Equiv.swap i j)).toLinearMap +
      Finsupp.lsingle w ∘ₗ demazure R h

private theorem swapDemazure_single (h : i ≠ j) (a w : G) (g : MvPolynomial σ R) :
    swapDemazure h a (Finsupp.single w g) =
      Finsupp.single (a * w) (rename (Equiv.swap i j) g) + Finsupp.single w (demazure R h g) := by
  simp [swapDemazure]

private theorem swapDemazure_mul_self (h : i ≠ j) {a : G} (ha : a * a = 1) :
    swapDemazure (R := R) h a * swapDemazure h a = 1 := by
  refine Finsupp.lhom_ext fun w g ↦ ?_
  simp [swapDemazure_single, demazure_rename_swap, ← mul_assoc, ha,
    rename_leftInverse (Equiv.swap_apply_self i j) g]

private theorem swapDemazure_commute (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) {a b : G} (hab : a * b = b * a) :
    Commute (swapDemazure (R := R) hij a) (swapDemazure hlm b) := by
  refine Finsupp.lhom_ext fun w g ↦ ?_
  have hd := LinearMap.congr_fun (demazure_comm (R := R) hij hlm hil him hjl hjm).eq g
  simp only [mul_apply_eq_comp] at hd
  have hr : rename (Equiv.swap i j) (rename (Equiv.swap l m) g) =
      rename (Equiv.swap l m) (rename (Equiv.swap i j) g) := by
    simp only [rename_rename, ← Equiv.Perm.coe_mul]
    rw [(Equiv.Perm.disjoint_swap_swap (by simp [*])).commute.eq]
  have h₁ : rename (Equiv.swap i j) (demazure R hlm g) =
      demazure R hlm (rename (Equiv.swap i j) g) := by
    rw [rename_demazure hlm (Equiv.swap i j).injective]
    congr 2 <;> simp [Equiv.swap_apply_of_ne_of_ne, hil.symm, him.symm, hjl.symm, hjm.symm]
  have h₂ : rename (Equiv.swap l m) (demazure R hij g) =
      demazure R hij (rename (Equiv.swap l m) g) := by
    rw [rename_demazure hij (Equiv.swap l m).injective]
    congr 2 <;> simp [Equiv.swap_apply_of_ne_of_ne, *]
  simp only [mul_apply_eq_comp, swapDemazure_single, map_add, hd, hr, h₁, h₂, ← mul_assoc, hab]
  abel

private theorem swapDemazure_braid (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hab : a * b * a = b * a * b) :
    swapDemazure (R := R) hij a * swapDemazure hjl b * swapDemazure hij a =
      swapDemazure hjl b * swapDemazure hij a * swapDemazure hjl b := by
  refine Finsupp.lhom_ext fun w g ↦ ?_
  have hd := LinearMap.congr_fun (demazure_braid (R := R) hij hjl hil) g
  have hr : rename (Equiv.swap i j) (rename (Equiv.swap j l) (rename (Equiv.swap i j) g)) =
      rename (Equiv.swap j l) (rename (Equiv.swap i j) (rename (Equiv.swap j l) g)) := by
    simp only [rename_rename, ← Equiv.Perm.coe_mul, ← mul_assoc]
    rw [swap_braid hij hjl.symm]
  have haw (c : G) : a * (a * c) = c := by rw [← mul_assoc, ha, one_mul]
  have hbw (c : G) : b * (b * c) = c := by rw [← mul_assoc, hb, one_mul]
  have habw : a * (b * (a * w)) = b * (a * (b * w)) := by simp only [← mul_assoc, hab]
  simp only [mul_apply_eq_comp] at hd
  -- Collect the coefficients of the six basis vectors `a b a w`, `a b w`, `b a w`, `a w`, `b w`
  -- and `w`.
  simp only [mul_apply_eq_comp, swapDemazure_single, map_add, haw, hbw, habw, hd, hr,
    rename_swap_rename_swap_demazure hij hjl hil, rename_swap_rename_swap_demazure' hij hjl hil,
    rename_swap_demazure_rename_swap_braid hij hjl hil, demazure_rename_swap_demazure hij hjl hil,
    demazure_rename_swap_demazure' hij hjl hil, Finsupp.single_add]
  abel

end SwapDemazure

variable (k : Type*) [CommRing k] (n : ℕ)

private theorem polynomialPermRepresentation_relations :
    Relations (A := Module.End k (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))
      (fun i ↦ swapDemazure (strand_ne_strandSucc i).symm (transposition i))
      (fun r ↦ Algebra.lsmul k k _ (X r : MvPolynomial (Fin n) k)) where
  x_comm r t := by
    refine Finsupp.lhom_ext fun w g ↦ ?_
    simp [mul_left_comm]
  s_mul_s i := swapDemazure_mul_self _ (transposition_mul_self i)
  braid {i j} h := by
    have hij : i ≠ j := by rintro rfl; omega
    have := swapDemazure_braid (R := k) (strandSucc_ne_strandSucc hij).symm
      (strand_ne_strandSucc i).symm (strand_ne_strandSucc_of_succ h).symm
      (transposition_mul_self j) (transposition_mul_self i) (transposition_braid (.inr h))
    simp only [strand_eq_strandSucc_of_succ h]
    exact this.symm
  distant {i j} h := by
    have hnd := nodup_strand_strandSucc_strand_strandSucc (.inl h)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hnd
    obtain ⟨⟨-, h₁, h₂⟩, ⟨h₃, h₄⟩, -⟩ := hnd
    exact swapDemazure_commute _ _ h₄ h₃ h₂ h₁ (transposition_mul_transposition_comm (.inl h))
  s_x_distant {i r} h₀ h₁ := by
    refine Finsupp.lhom_ext fun w g ↦ ?_
    simp [swapDemazure_single, demazure_X_mul_of_ne _ h₁ h₀, Equiv.swap_apply_of_ne_of_ne h₁ h₀]
  s_x_succ i := by
    refine Finsupp.lhom_ext fun w g ↦ ?_
    simp [swapDemazure_single, demazure_X_left_mul]
    abel

/-- The degenerate affine Hecke algebra acts on the free polynomial module with basis the symmetric
group: `x r` multiplies coefficients by `X r`, and `s i` acts on `g ⊗ w` by
`(s i • g) ⊗ s i w + ∂ g ⊗ w`, where `∂ g = (g - s i • g) / (X (i + 1) - X i)`. -/
def polynomialPermRepresentation : DegenerateAffineHeckeAlgebra k n →ₐ[k]
    Module.End k (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  lift _ _ (polynomialPermRepresentation_relations k n)

variable {k n}

/-- The generator `s i` acts by the adjacent transposition, corrected by a divided difference. -/
@[simp]
theorem polynomialPermRepresentation_s_single (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (g : MvPolynomial (Fin n) k) :
    polynomialPermRepresentation k n (s i) (Finsupp.single w g) =
      Finsupp.single (transposition i * w) (rename (transposition i) g) +
        Finsupp.single w (demazure k (strand_ne_strandSucc i).symm g) := by
  rw [polynomialPermRepresentation, lift_s, swapDemazure_single, Equiv.swap_comm,
    ← transposition_eq_swap]

/-- A polynomial acts by multiplication on coefficients. -/
@[simp]
theorem polynomialPermRepresentation_polynomialMap (f : MvPolynomial (Fin n) k)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    polynomialPermRepresentation k n (polynomialMap k n f) v = f • v := by
  have h : (polynomialPermRepresentation k n).comp (polynomialMap k n) = Algebra.lsmul k k _ := by
    ext r : 1
    refine Finsupp.lhom_ext fun w g ↦ ?_
    simp [polynomialPermRepresentation]
  exact LinearMap.congr_fun (DFunLike.congr_fun h f) v

/-- The generator `x r` acts by multiplication by `X r` on coefficients. -/
@[simp]
theorem polynomialPermRepresentation_x (r : Fin n)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    polynomialPermRepresentation k n (x r) v = (X r : MvPolynomial (Fin n) k) • v := by
  rw [← polynomialMap_X, polynomialPermRepresentation_polynomialMap]

/-- On the constant coefficient `1`, permutations act by left translation of the basis. -/
@[simp]
theorem polynomialPermRepresentation_ofPerm_single_one (v w : Equiv.Perm (Fin n)) :
    polynomialPermRepresentation k n (ofPerm k n v) (Finsupp.single w 1) =
      Finsupp.single (v * w) 1 := by
  induction v using (permCoxeterSystem n).simple_induction_left with
  | one => simp
  | mul_simple_left v i hv =>
    simp [permCoxeterSystem_simple, hv, mul_assoc]

/-- The map `f ⊗ w ↦ f * w` from the free polynomial module to the algebra. -/
private def ofFinsupp : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
    DegenerateAffineHeckeAlgebra k n :=
  Finsupp.linearCombination _ (ofPerm k n)

private theorem ofFinsupp_single (w : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) k) :
    ofFinsupp (Finsupp.single w f) = polynomialMap k n f * ofPerm k n w := by
  simp [ofFinsupp, polynomial_smul_def]

/-- The map `f ⊗ w ↦ f * w` intertwines the representation with left multiplication. -/
private theorem ofFinsupp_polynomialPermRepresentation (z : DegenerateAffineHeckeAlgebra k n)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    ofFinsupp (polynomialPermRepresentation k n z v) = z * ofFinsupp v := by
  induction z using induction_on generalizing v with
  | algebraMap a =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.map_smul_of_tower,
      Algebra.smul_def]
  | x r => rw [polynomialPermRepresentation_x, map_smul, polynomial_smul_def, polynomialMap_X]
  | s i =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, mul_add, hv, hv']
    | single w g =>
      rw [polynomialPermRepresentation_s_single, map_add, ofFinsupp_single, ofFinsupp_single,
        ofFinsupp_single, ← mul_assoc, s_mul_polynomialMap, map_mul, ofPerm_transposition,
        add_mul, mul_assoc]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | mul a b ha hb => rw [map_mul, mul_apply_eq_comp, ha, hb, mul_assoc]

/-- The value of a representing operator at `1 ⊗ 1` recovers the free polynomial module. -/
private theorem polynomialPermRepresentation_ofFinsupp
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    polynomialPermRepresentation k n (ofFinsupp v) (Finsupp.single 1 1) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, map_add, LinearMap.add_apply, hv, hv']
  | single w g => simp [ofFinsupp_single]

private theorem ofFinsupp_polynomialPermRepresentation_single_one
    (z : DegenerateAffineHeckeAlgebra k n) :
    ofFinsupp (polynomialPermRepresentation k n z (Finsupp.single 1 1)) = z := by
  rw [ofFinsupp_polynomialPermRepresentation, ofFinsupp_single, map_one, map_one, one_mul, mul_one]

variable (k n)

/-- The representation on the free polynomial module with basis the symmetric group is faithful. -/
theorem polynomialPermRepresentation_injective :
    Function.Injective (polynomialPermRepresentation k n) := fun y z h ↦ by
  rw [← ofFinsupp_polynomialPermRepresentation_single_one y, h,
    ofFinsupp_polynomialPermRepresentation_single_one]

private theorem ofFinsupp_bijective : Function.Bijective (ofFinsupp (k := k) (n := n)) :=
  ⟨Function.LeftInverse.injective
    (g := fun z ↦ polynomialPermRepresentation k n z (Finsupp.single 1 1))
    polynomialPermRepresentation_ofFinsupp,
    fun z ↦ ⟨_, ofFinsupp_polynomialPermRepresentation_single_one z⟩⟩

/-- Over the polynomial ring, the degenerate affine Hecke algebra is free as a left module, with
basis the permutations. -/
def polynomialBasis : Module.Basis (Equiv.Perm (Fin n)) (MvPolynomial (Fin n) k)
    (DegenerateAffineHeckeAlgebra k n) :=
  .ofRepr (LinearEquiv.ofBijective ofFinsupp (ofFinsupp_bijective k n)).symm

variable {k n}

/-- The basis vector over the polynomial ring at a permutation is the image of that permutation. -/
@[simp]
theorem polynomialBasis_apply (w : Equiv.Perm (Fin n)) :
    polynomialBasis k n w = ofPerm k n w := by
  simp [polynomialBasis, ofFinsupp_single]

/-- The coordinates over the polynomial ring are read off from the action on `1 ⊗ 1`. -/
theorem polynomialBasis_repr (z : DegenerateAffineHeckeAlgebra k n) :
    (polynomialBasis k n).repr z = polynomialPermRepresentation k n z (Finsupp.single 1 1) := by
  rw [polynomialBasis, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
    ofFinsupp_polynomialPermRepresentation_single_one]

/-- Over a commutative coefficient ring, the polynomial-basis coordinates of a polynomial image
are the input polynomial at the identity permutation and zero elsewhere. -/
@[simp]
theorem polynomialBasis_repr_polynomialMap (f : MvPolynomial (Fin n) k) :
    (polynomialBasis k n).repr (polynomialMap k n f) = Finsupp.single 1 f := by
  simp [polynomialBasis_repr, polynomialPermRepresentation_polynomialMap, Finsupp.smul_single,
    smul_eq_mul]

variable (k n)

/-- **The PBW basis** `x^a * w` of the degenerate affine Hecke algebra, indexed by exponent vectors
`a` and permutations `w`. -/
def basis : Module.Basis ((Fin n →₀ ℕ) × Equiv.Perm (Fin n)) k (DegenerateAffineHeckeAlgebra k n) :=
  (basisMonomials (Fin n) k).smulTower (polynomialBasis k n)

variable {k n}

/-- A PBW basis vector is a monomial in the generators `x r` times a permutation. -/
@[simp]
theorem basis_apply (a : Fin n →₀ ℕ) (w : Equiv.Perm (Fin n)) :
    basis k n (a, w) = polynomialMap k n (monomial a 1) * ofPerm k n w := by
  simp [basis, polynomial_smul_def]

/-- The PBW coordinate at `(a, w)` is the coefficient at `a` of the coordinate at `w` over the
polynomial ring. With `polynomialBasis_repr`, this reads PBW coordinates off the action on
`1 ⊗ 1`. -/
theorem basis_repr (z : DegenerateAffineHeckeAlgebra k n) (a : Fin n →₀ ℕ)
    (w : Equiv.Perm (Fin n)) :
    (basis k n).repr z (a, w) = ((polynomialBasis k n).repr z w).coeff a :=
  Module.Basis.smulTower_repr_mk _ _ z a w

/-- In terms of the generators, the PBW basis vector at the exponent vector `a` and the permutation
spelled by a word `ω`, reduced or not, is `x₀^(a 0) ⋯ x_(n-1)^(a (n-1)) * s_(ω₁) ⋯ s_(ωₘ)`. -/
theorem basis_apply_wordProd (a : Fin n →₀ ℕ) (ω : List (Fin (n - 1))) :
    basis k n (a, (permCoxeterSystem n).wordProd ω) =
      (List.ofFn fun r ↦ x r ^ a r).prod * (ω.map s).prod := by
  rw [basis_apply, polynomialMap_monomial, one_smul, ofPerm_wordProd]

/-- The degenerate affine Hecke algebra is free over its coefficient ring. -/
instance : Module.Free k (DegenerateAffineHeckeAlgebra k n) := .of_basis (basis k n)

/-- The degenerate affine Hecke algebra is free over the polynomial ring. -/
instance : Module.Free (MvPolynomial (Fin n) k) (DegenerateAffineHeckeAlgebra k n) :=
  .of_basis (polynomialBasis k n)

/-- The degenerate affine Hecke algebra is finite over the polynomial ring. -/
instance : Module.Finite (MvPolynomial (Fin n) k) (DegenerateAffineHeckeAlgebra k n) :=
  .of_basis (polynomialBasis k n)

variable (k n)

/-- The polynomial ring embeds in the degenerate affine Hecke algebra. -/
theorem polynomialMap_injective : Function.Injective (polynomialMap k n) := fun f g h ↦ by
  have := congrArg (fun z ↦ polynomialPermRepresentation k n z (Finsupp.single 1 1)) h
  simpa [(Finsupp.single_injective _).eq_iff] using this

/-- The group algebra of the symmetric group embeds in the degenerate affine Hecke algebra. -/
theorem groupAlgebraMap_injective : Function.Injective (groupAlgebraMap k n) := by
  refine LinearMap.injective_of_linearIndependent (f := (groupAlgebraMap k n).toLinearMap)
    (MonoidAlgebra.basis (Equiv.Perm (Fin n)) k).span_eq ?_
  -- The images of the permutations are the PBW basis vectors with trivial exponent.
  convert (basis k n).linearIndependent.comp (fun w ↦ (0, w)) (Prod.mk_right_injective 0)
  ext w
  simp [basis_apply]

/-- The symmetric group embeds in the degenerate affine Hecke algebra over a nonzero ring. -/
theorem ofPerm_injective [Nontrivial k] : Function.Injective (ofPerm k n) := fun v w h ↦
  (polynomialBasis k n).injective (by simpa using h)

/-- The degenerate affine Hecke algebra over a nonzero ring is nonzero. -/
instance [Nontrivial k] : Nontrivial (DegenerateAffineHeckeAlgebra k n) :=
  (polynomialMap_injective k n).nontrivial

end TauCeti.DegenerateAffineHeckeAlgebra
