/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Weight
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points

/-!
# Torus weights and formal characters of binary forms

The group `SL₂` acts on the binary forms `k[x, y]_d` of degree `d`, the polynomial functions of
degree `d` on its standard representation. This file computes the action of the diagonal torus
`T = {diag(t, t⁻¹)}`: the monomial `xⁱ yʲ` is a weight vector, scaled by `tʲ⁻ⁱ`. The character
lattice of `T` is free of rank one on the fundamental weight, so the weights are integers and the
monomial `xⁱ yᵈ⁻ⁱ` has weight `d - 2i`.

Consequently the binary forms of degree `d` have the weights `d, d - 2, …, -d`, each of
multiplicity one, and their formal character is `e(d) + e(d - 2) + ⋯ + e(-d)`, the Weyl character
of highest weight `d`. This is the character of the induced module of highest weight `d` in every
characteristic. The simple socle of the binary forms, the simple module of highest weight `d`, is
spanned by the monomials `xⁱ yᵈ⁻ⁱ` whose binomial coefficient `d choose i` is nonzero in `k`, so
its character keeps exactly the weights `d - 2i` with `d choose i ≠ 0`. In characteristic zero
that is the whole Weyl character; in characteristic `p` it is a proper part of it as soon as some
`d choose i` is divisible by `p`. For example the simple module of highest weight `4` in
characteristic `3` has the weights `±4` and `±2` and misses the weight `0`, and the simple module
of highest weight `2` in characteristic `2` has the weights `±2` only.

The torus action is computed once for `SL_{r+1}`: the standard representation is diagonal on the
diagonal torus, so by `TauCeti.Comodule.corestrict_polynomial_eq_ofWeights` its polynomial
functions are diagonal in the monomial basis. The characters then follow from
`TauCeti.Subcomodule.formalCharacter_of_corestrict_eq_ofWeights`, which reads off the formal
character of a subrepresentation spanned by part of a weight basis.

A character of `T` is written `TauCeti.SplitTorus.weightCharacter fun _ ↦ n`, the character
`diag(t, t⁻¹) ↦ tⁿ`, for an integer `n`.

## Main results

* `TauCeti.SpecialLinear.corestrict_polynomialComodule_diagonalTorusCoordinateMap_eq_ofWeights`:
  on the diagonal torus of `SL_{r+1}`, polynomial functions on the standard representation are
  diagonal in the monomial basis.
* `TauCeti.SpecialLinear.corestrict_polynomialComodule_two_diagonalTorusCoordinateMap_eq_ofWeights`:
  for `SL₂`, the monomial `xⁱ yʲ` has weight `j - i`.
* `TauCeti.SpecialLinear.binaryFormsMonomialBasis_mem_cocharacterWeightSpace`: the monomial
  `xⁱ yᵈ⁻ⁱ` has weight `d - 2i` for the cocharacter `t ↦ diag(t, t⁻¹)`.
* `TauCeti.SpecialLinear.formalCharacter_binaryForms`: the formal character of the binary forms
  of degree `d` is `∑ i ≤ d, e(d - 2i)`.
* `TauCeti.SpecialLinear.finrank_weightSpace_binaryForms`: each weight `d - 2i`, `i ≤ d`, has
  multiplicity one.
* `TauCeti.SpecialLinear.formalCharacter_binaryFormsSocle`: the formal character of the simple
  socle is the sum of the `e(d - 2i)` with `d choose i` nonzero in `k`;
  `TauCeti.SpecialLinear.formalCharacter_binaryFormsSocle_of_charP` restates it in
  characteristic `p`, and `TauCeti.SpecialLinear.finrank_weightSpace_binaryFormsSocle` gives the
  multiplicities.
* `TauCeti.SpecialLinear.formalCharacter_binaryFormsSocle_four_of_charP_three` and
  `TauCeti.SpecialLinear.formalCharacter_binaryFormsSocle_two_of_charP_two`: the two examples
  above.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, Chapter 2
  (simple modules and the example of `SL₂`) and Chapter 5 (formal characters).
-/

public section

open Module MvPolynomial

namespace TauCeti.SpecialLinear

universe u

/-! ### Polynomial functions on the standard representation -/

section Polynomial

variable (r : ℕ) (R : Type u) [CommRing R]

/-- **The diagonal torus of `SL_{r+1}` acts diagonally on polynomial functions.** Corestricted
along the coordinate morphism of the diagonal torus, the comodule of polynomial functions on the
standard representation of `SL_{r+1}` is diagonal in the monomial basis: the coordinate function
`X a` has weight `-ε_a`, the inverse of the `a`-th standard weight, and a monomial has the product
of the weights of its variables. -/
theorem corestrict_polynomialComodule_diagonalTorusCoordinateMap_eq_ofWeights :
    letI := polynomialComodule R (r + 1)
    Comodule.Corestrict (M := MvPolynomial (Fin (r + 1)) R)
        (diagonalTorusCoordinateMap r R).hom.toCoalgHom =
      Comodule.ofWeights (basisMonomials (Fin (r + 1)) R)
        (ComoduleAlgebra.monomialWeight fun a ↦
          (SplitTorus.weightCharacter (diagonalTorusWeight.{u} r a))⁻¹) :=
  letI := standardComodule R (r + 1)
  Comodule.corestrict_polynomial_eq_ofWeights (diagonalTorusCoordinateMap r R).hom
    (Pi.basisFun R (Fin (r + 1))) _
    (corestrict_standardComodule_diagonalTorusCoordinateMap_eq_ofWeights r R)

end Polynomial

/-! ### Binary monomials -/

section Monomial

/-- In the fundamental-weight coordinate of the diagonal torus of `SL₂`, the monomial `xⁱ yʲ`
has weight `j - i`. -/
private theorem monomialWeight_inv_weightCharacter_diagonalTorusWeight (m : Fin 2 →₀ ℕ) :
    ComoduleAlgebra.monomialWeight
        (fun a ↦ (SplitTorus.weightCharacter (diagonalTorusWeight.{u} 1 a))⁻¹) m =
      SplitTorus.weightCharacter fun _ ↦ (m 1 : ℤ) - m 0 := by
  rw [ComoduleAlgebra.monomialWeight_eq_prod, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
    Fin.prod_univ_two, diagonalTorusWeight_one_zero, diagonalTorusWeight_one_one]
  refine Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)
  simp
  ring

variable (R : Type u) [CommRing R]

/-- **Torus weights of binary monomials.** Corestricted along the coordinate morphism of the
diagonal torus `{diag(t, t⁻¹)}` of `SL₂`, the comodule of polynomial functions on the standard
representation is diagonal in the monomial basis, and the monomial `xⁱ yʲ` has weight `j - i` in
the fundamental-weight coordinate of the character lattice: the torus scales it by `tʲ⁻ⁱ`. -/
theorem corestrict_polynomialComodule_two_diagonalTorusCoordinateMap_eq_ofWeights :
    letI := polynomialComodule R 2
    Comodule.Corestrict (M := MvPolynomial (Fin 2) R)
        (diagonalTorusCoordinateMap 1 R).hom.toCoalgHom =
      Comodule.ofWeights (basisMonomials (Fin 2) R) fun m ↦
        SplitTorus.weightCharacter fun _ : ULift.{u} (Fin 1) ↦ (m 1 : ℤ) - m 0 := by
  rw [corestrict_polynomialComodule_diagonalTorusCoordinateMap_eq_ofWeights]
  exact congrArg _ (funext monomialWeight_inv_weightCharacter_diagonalTorusWeight)

attribute [local instance] polynomialComodule

/-- **Weights of the monomial basis for the coroot.** The monomial `xⁱ yᵈ⁻ⁱ` of the binary forms of
degree `d` has weight `d - 2i` for the cocharacter `t ↦ diag(t, t⁻¹)` of `SL₂`. -/
theorem binaryFormsMonomialBasis_mem_cocharacterWeightSpace (d : ℕ) (i : Fin (d + 1)) :
    binaryFormsMonomialBasis R d i ∈
      (simpleCorootCocharacter 1 R 0).cocharacterWeightSpace (binaryForms R d) (d - 2 * i) := by
  -- The generic point of the coroot is the matrix `diag(T, T⁻¹)`.
  have hT : (pointsMulEquiv (R := R) (A := LaurentPolynomial R) 2
      (WithConv.toConv (simpleCorootCocharacter 1 R 0).toAlgHom) : Matrix (Fin 2) (Fin 2) _) =
        !![(LaurentPolynomial.genericUnit R : LaurentPolynomial R), 0;
          0, ((LaurentPolynomial.genericUnit R)⁻¹ : (LaurentPolynomial R)ˣ)] := by
    rw [← BialgHom.genericPoint_self, Cocharacter.genericPoint_eq_pointsHom,
      pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [BialgHom.cocharacterWeightSpace_eq_comap_of_injective _ (Subcomodule.subtype _)
    (Subcomodule.subtype_injective _), Submodule.mem_comap,
    BialgHom.mem_cocharacterWeightSpace_iff_endOfPoint]
  have hb : (Subcomodule.subtype (binaryForms R d)).toLinearMap (binaryFormsMonomialBasis R d i) =
      X 0 ^ (i : ℕ) * X 1 ^ (d - i : ℕ) := by
    rw [Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply, binaryFormsMonomialBasis_apply,
      coe_binaryFormsMonomial, polynomialMonomial_of_le (Nat.sub_le _ _), Nat.sub_sub_self i.is_le]
  have hw : (((LaurentPolynomial.genericUnit R)⁻¹ : (LaurentPolynomial R)ˣ) :
      LaurentPolynomial R) ^ (i : ℕ) * (LaurentPolynomial.genericUnit R : LaurentPolynomial R) ^
        (d - i : ℕ) = LaurentPolynomial.T (d - 2 * i) := by
    rw [LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    congr 1
    have := i.is_le
    push_cast [this]
    ring
  rw [hb, ← WithConv.ofConv_toConv (simpleCorootCocharacter 1 R 0).toAlgHom,
    endOfPoint_binaryForm_monomial_of_diagonal _ _ hT, hw, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

end Monomial

/-! ### Formal characters -/

section Character

variable {k : Type u} [Field k] {d : ℕ}

attribute [local instance] polynomialComodule

/-- The formal character on the diagonal torus of a subrepresentation of the polynomial functions
spanned by the monomials `xⁱ yᵈ⁻ⁱ` with `P i`. -/
private theorem formalCharacter_of_toSubmodule_eq_restrictSupport
    (N : Subcomodule k (coordinateHopfAlgebra k 2) (MvPolynomial (Fin 2) k))
    [FiniteDimensional k N] (P : ℕ → Prop) [DecidablePred P]
    (hN : N.toSubmodule = restrictSupport k {m | m 0 + m 1 = d ∧ P (m 0)}) :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))) N :=
      Comodule.Corestrict (M := N) (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) N =
      ∑ i ∈ (Finset.range (d + 1)).filter P,
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) 1 := by
  -- The exponents of the spanning monomials, indexed by the exponent of `x`.
  let e : ℕ ↪ (Fin 2 →₀ ℕ) :=
    ⟨fun i ↦ Finsupp.single 0 i + Finsupp.single 1 (d - i), fun i j h ↦ by
      simpa using DFunLike.congr_fun h 0⟩
  have hS : {m : Fin 2 →₀ ℕ | m 0 + m 1 = d ∧ P (m 0)} =
      ↑(((Finset.range (d + 1)).filter P).map e) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm, hP⟩
      have hm1 : d - m 0 = m 1 := by omega
      refine ⟨m 0, ⟨by omega, hP⟩, Finsupp.ext fun j ↦ ?_⟩
      fin_cases j <;> simp [e, hm1]
    · rintro ⟨i, ⟨hi, hP⟩, rfl⟩
      simpa [e] using ⟨by omega, hP⟩
  rw [Subcomodule.formalCharacter_of_corestrict_eq_ofWeights _ (basisMonomials (Fin 2) k) _
      (corestrict_polynomialComodule_two_diagonalTorusCoordinateMap_eq_ofWeights k) N
      (((Finset.range (d + 1)).filter P).map e)
      (by rw [hN, hS, restrictSupport_eq_span, coe_basisMonomials]), Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hw : ((e i 1 : ℕ) : ℤ) - (e i 0 : ℕ) = d - 2 * i := by
    simp [e]
    omega
  exact congrArg (fun z : ℤ ↦ MonoidAlgebra.single
    (SplitTorus.weightCharacter fun _ : ULift.{u} (Fin 1) ↦ z) (1 : ℤ)) hw

/-- The multiplicity of the character `t ↦ tᵈ⁻²ⁱ` in a sum of such characters over a set `S` of
indices is one or zero according to whether `i` lies in `S`. -/
private theorem coeff_sum_single_weightCharacter (S : Finset ℕ) (i : ℕ) :
    (∑ j ∈ S, MonoidAlgebra.single
        (SplitTorus.weightCharacter fun _ : ULift.{u} (Fin 1) ↦ (d : ℤ) - 2 * j) (1 : ℤ)).coeff
      (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) = if i ∈ S then 1 else 0 := by
  have h (j : ℕ) : SplitTorus.weightCharacter (fun _ : ULift.{u} (Fin 1) ↦ (d : ℤ) - 2 * i) =
      SplitTorus.weightCharacter (fun _ ↦ (d : ℤ) - 2 * j) ↔ i = j := by
    rw [SplitTorus.weightCharacter_injective.eq_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have := congrFun h ⟨0⟩
    omega
  simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply, h]

variable (k d)

/-- **The formal character of the binary forms.** On the diagonal torus `{diag(t, t⁻¹)}` of
`SL₂` the binary forms of degree `d` have the formal character `e(d) + e(d - 2) + ⋯ + e(-d)`,
the Weyl character of highest weight `d`: the monomial `xⁱ yᵈ⁻ⁱ` spans the weight space of weight
`d - 2i`. -/
theorem formalCharacter_binaryForms :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (binaryForms k d) :=
      Comodule.Corestrict (M := binaryForms k d) (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) (binaryForms k d) =
      ∑ i ∈ Finset.range (d + 1),
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) 1 := by
  have h := formalCharacter_of_toSubmodule_eq_restrictSupport (d := d) (binaryForms k d)
    (fun _ ↦ True) <| by
      rw [binaryForms_toSubmodule, homogeneousSubmodule_eq_finsupp_supported]
      congr 1
      ext m
      simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rwa [Finset.filter_true_of_mem fun _ _ ↦ trivial] at h

variable {d} in
/-- **The weights of the binary forms have multiplicity one.** For `i ≤ d` the weight space of
weight `d - 2i` of the binary forms of degree `d` is a line, spanned by `xⁱ yᵈ⁻ⁱ`. -/
theorem finrank_weightSpace_binaryForms {i : ℕ} (hi : i ≤ d) :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (binaryForms k d) :=
      Comodule.Corestrict (M := binaryForms k d) (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    finrank k (Comodule.weightSpace k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) (binaryForms k d)
      (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i)) = 1 := by
  let _ : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
      (binaryForms k d) :=
    Comodule.Corestrict (M := binaryForms k d) (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
  rw [← Nat.cast_inj (R := ℤ), ← Comodule.formalCharacter_coeff, formalCharacter_binaryForms,
    coeff_sum_single_weightCharacter, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)),
    Nat.cast_one]

/-- **The formal character of the simple socle of the binary forms.** On the diagonal torus of
`SL₂` the socle `L(d)` of the binary forms of degree `d` has as formal character the sum of the
`e(d - 2i)` over the `0 ≤ i ≤ d` whose binomial coefficient `d choose i` is nonzero in `k`. In
characteristic zero this is the whole Weyl character; in general it is the character of the
simple module of highest weight `d`. -/
theorem formalCharacter_binaryFormsSocle [DecidableEq k] :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (binaryFormsSocle k d) :=
      Comodule.Corestrict (M := binaryFormsSocle k d)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) (binaryFormsSocle k d) =
      ∑ i ∈ (Finset.range (d + 1)).filter fun i ↦ (d.choose i : k) ≠ 0,
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) 1 :=
  formalCharacter_of_toSubmodule_eq_restrictSupport (binaryFormsSocle k d)
    (fun i ↦ (d.choose i : k) ≠ 0) (binaryFormsSocle_toSubmodule k d)

/-- **The formal character of the simple socle in characteristic `p`** is the sum of the
`e(d - 2i)` over the `0 ≤ i ≤ d` whose binomial coefficient `d choose i` is not divisible by
`p`. -/
theorem formalCharacter_binaryFormsSocle_of_charP (p : ℕ) [CharP k p] :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (binaryFormsSocle k d) :=
      Comodule.Corestrict (M := binaryFormsSocle k d)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) (binaryFormsSocle k d) =
      ∑ i ∈ (Finset.range (d + 1)).filter fun i ↦ ¬p ∣ d.choose i,
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i) 1 := by
  classical
  rw [formalCharacter_binaryFormsSocle,
    Finset.filter_congr fun i _ ↦ (CharP.cast_eq_zero_iff k p (d.choose i)).not]

variable {d} in
/-- **Weight multiplicities of the simple socle.** The weight `d - 2i` occurs in the socle of the
binary forms of degree `d` with multiplicity one when `d choose i` is nonzero in `k`, and does
not occur otherwise. -/
theorem finrank_weightSpace_binaryFormsSocle [DecidableEq k] (i : ℕ) :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (binaryFormsSocle k d) :=
      Comodule.Corestrict (M := binaryFormsSocle k d)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    finrank k (Comodule.weightSpace k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))
      (binaryFormsSocle k d) (SplitTorus.weightCharacter fun _ ↦ (d : ℤ) - 2 * i)) =
        if (d.choose i : k) = 0 then 0 else 1 := by
  let _ : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
      (binaryFormsSocle k d) :=
    Comodule.Corestrict (M := binaryFormsSocle k d)
      (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
  rw [← Nat.cast_inj (R := ℤ), ← Comodule.formalCharacter_coeff, formalCharacter_binaryFormsSocle,
    coeff_sum_single_weightCharacter]
  have hmem : i ∈ (Finset.range (d + 1)).filter (fun i ↦ (d.choose i : k) ≠ 0) ↔
      (d.choose i : k) ≠ 0 := by
    rw [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro h
    by_contra hi
    exact h (by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero])
  by_cases h : (d.choose i : k) = 0
  · rw [ite_eq_right (hmem.not.mpr (not_not.mpr h)), ite_eq_left h, Nat.cast_zero]
  · rw [ite_eq_left (hmem.mpr h), ite_eq_right h, Nat.cast_one]

/-- In characteristic `3` the simple module of highest weight `4`, the socle of the binary
quartics, has the weights `±4` and `±2`, each of multiplicity one, and misses the weight `0`. -/
theorem formalCharacter_binaryFormsSocle_four_of_charP_three [CharP k 3] :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (binaryFormsSocle k 4) :=
      Comodule.Corestrict (M := binaryFormsSocle k 4)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) (binaryFormsSocle k 4) =
      MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ 4) 1 +
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ 2) 1 +
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ -2) 1 +
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ -4) 1 := by
  rw [formalCharacter_binaryFormsSocle_of_charP k 4 3,
    show (Finset.range (4 + 1)).filter (fun i ↦ ¬3 ∣ Nat.choose 4 i) = {0, 1, 3, 4} by decide]
  simp [add_assoc]

/-- In characteristic `2` the simple module of highest weight `2`, the socle of the binary
quadratic forms, has the weights `±2` only: it is the Frobenius twist of the standard
representation. -/
theorem formalCharacter_binaryFormsSocle_two_of_charP_two [CharP k 2] :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)))
        (binaryFormsSocle k 2) :=
      Comodule.Corestrict (M := binaryFormsSocle k 2)
        (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) (binaryFormsSocle k 2) =
      MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ 2) 1 +
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ -2) 1 := by
  rw [formalCharacter_binaryFormsSocle_of_charP k 2 2,
    show (Finset.range (2 + 1)).filter (fun i ↦ ¬2 ∣ Nat.choose 2 i) = {0, 2} by decide]
  simp

end Character

end TauCeti.SpecialLinear
